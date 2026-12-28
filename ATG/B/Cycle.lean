module

public import ATG.B.Golden
public import ATG.Types.Selection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Fin

/-! Select a uniform even cycle by two deterministic tests on independent
copies of the path law. Both endpoints keep their original word. -/

@[expose] public section
noncomputable section

namespace ATG.B.Cycle

open ATG.Types Real Finset
open scoped goldenRatio Classical

/-- The single-site law in the order 00, 10, 01, with 11 forbidden. -/
def cell (z x y : ℝ) : Bool → Bool → ℝ
  | false, false => z
  | true, false => x
  | false, true => y
  | true, true => 0

abbrev Word (n : ℕ) := Fin n → Bool

def iid (n : ℕ) (z x y : ℝ) (w : Word n × Word n) : ℝ :=
  ∏ k, cell z x y (w.1 k) (w.2 k)

variable {z x y : ℝ}

theorem iid_mem (n : ℕ) (hz : 0 ≤ z) (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : z+x+y = 1) :
    iid n z x y ∈ laws (Word n × Word n) := by
  constructor
  · intro w
    apply prod_nonneg
    intro k _
    cases w.1 k <;> cases w.2 k <;> simp [cell,hz,hx,hy]
  · rw [Fintype.sum_prod_type]
    have h (u : Word n) :
        (∑ v : Word n, iid n z x y (u,v)) = ∏ k, ∑ b, cell z x y (u k) b := by
      rw [Fintype.prod_sum]
      rfl
    simp only [h]
    rw [← Fintype.prod_sum (fun (_ : Fin n) (a : Bool) => ∑ b, cell z x y a b)]
    have h1 : ∑ a, ∑ b, cell z x y a b = 1 := by
      simp only [Fintype.sum_bool, cell]
      linarith
    simp only [h1, prod_const_one]

variable {n : ℕ}

/-- A mark at a single coordinate. -/
def mark (i : Fin n) : Word n := fun k => decide (k = i)

/-- A zero at two consecutive coordinates and ones elsewhere. -/
def holes [NeZero n] (j : Fin n) : Word n := fun k => decide (k ≠ j ∧ k ≠ j + 1)

theorem mark_injective : Function.Injective (mark (n := n)) := by
  intro i j h
  simpa [mark] using congrFun h i

variable [NeZero n]

theorem successor_ne (hn : 3 ≤ n) (j : Fin n) : j + 1 ≠ j := by
  cases n with
  | zero => omega
  | succ m =>
    intro h
    have ht := congrArg Fin.val h
    rw [Fin.val_add_one] at ht
    split at ht <;> simp_all
    omega

theorem two_steps_ne (hn : 3 ≤ n) (j : Fin n) : j + 1 + 1 ≠ j := by
  cases n with
  | zero => omega
  | succ m =>
    intro h
    have ht := congrArg Fin.val h
    have h' := Fin.val_add_one j
    rw [Fin.val_add_one] at ht
    split at h' <;> split at ht <;> simp_all <;> omega

theorem holes_injective (hn : 3 ≤ n) : Function.Injective (holes (n := n)) := by
  intro i j h
  by_contra hij
  have hi : i = j + 1 := by
    have h0 := congrFun h i
    simpa [holes, hij] using h0
  have hj : j = i + 1 := by
    have h0 := congrFun h.symm j
    simpa [holes, Ne.symm hij] using h0
  rw [hi] at hj
  exact two_steps_ne hn j hj.symm

/-- The pair indexed by j and a bit joins the right vertex j to one of
the left vertices j and j+1. -/
def pair (s : Fin n × Bool) : Word n × Word n :=
  (mark (if s.2 then s.1+1 else s.1), holes s.1)

theorem pair_injective (hn : 3 ≤ n) : Function.Injective (pair (n := n)) := by
  rintro ⟨j,b⟩ ⟨k,c⟩ h
  have he := holes_injective hn (show holes j = holes k from congrArg Prod.snd h)
  subst k
  have h' := mark_injective (show mark (if b then j+1 else j) =
    mark (if c then j+1 else j) from congrArg Prod.fst h)
  cases b <;> cases c <;> simp_all [successor_ne hn j, Ne.symm (successor_ne hn j)]

/-- All selected pairs off the cycle contain a forbidden 11. -/
theorem off_cycle {i j : Fin n} (h : i ≠ j) (h' : i ≠ j+1) :
    iid n z x y (mark i, holes j) = 0 := by
  apply prod_eq_zero (mem_univ i)
  simp [cell, mark, holes, h, h']

/-- The two distinguished positions contribute x and z in some order.
Every other position contributes y. -/
theorem pair_mass (hn : 3 ≤ n) (s : Fin n × Bool) :
    iid n z x y (pair s) = z * x * y ^ (n-2) := by
  obtain ⟨j,b⟩ := s
  let f := fun k => cell z x y ((pair (j,b)).1 k) ((pair (j,b)).2 k)
  have hj := successor_ne hn j
  have hm : j+1 ∈ univ.erase j := mem_erase.mpr ⟨hj, mem_univ _⟩
  have hxy : f j * f (j+1) = z*x := by
    cases b <;> simp [f, pair, cell, mark, holes, hj, Ne.symm hj, mul_comm]
  have hy : ∏ k ∈ (univ.erase j).erase (j+1), f k = y ^ (n-2) := by
    have hcard : #((univ.erase j).erase (j+1)) = n-2 := by
      rw [card_erase_of_mem hm, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
      omega
    rw [← hcard, ← prod_const]
    apply prod_congr rfl
    intro k hk
    have hk1 := (mem_erase.mp hk).1
    have hk0 := (mem_erase.mp (mem_erase.mp hk).2).1
    cases b <;> simp [f, pair, cell, mark, holes, hk1, hk0]
  change ∏ k, f k = _
  rw [← mul_prod_erase _ _ (mem_univ j), ← mul_prod_erase _ _ hm, ← mul_assoc, hxy, hy]

/-- The uniform cycle law viewed on the full alphabet of pairs of words. -/
def uniform (n : ℕ) [NeZero n] (w : Word n × Word n) : ℝ :=
  if w ∈ Set.range pair then ((2:ℝ)*n)⁻¹ else 0

theorem uniform_pair (s : Fin n × Bool) :
    uniform n (pair s) = ((2:ℝ)*n)⁻¹ := by
  simp [uniform]

theorem uniform_mem (hn : 3 ≤ n) : uniform n ∈ laws (Word n × Word n) := by
  constructor
  · intro w
    unfold uniform
    split <;> positivity
  · have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    rw [← Fintype.sum_of_injective pair (pair_injective hn)
      (fun _ => ((2:ℝ)*n)⁻¹) (uniform n) (fun w hw => by simp [uniform, hw])
      (fun s => (uniform_pair s).symm)]
    rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
    push_cast
    field_simp

def leftTest (u : Word n) : ℝ := if u ∈ Set.range mark then 1 else 0
def rightTest (v : Word n) : ℝ := if v ∈ Set.range holes then 1 else 0

def success (n : ℕ) (z x y : ℝ) : ℝ := (2*n : ℝ) * (z*x*y^(n-2))

theorem filter_eq (hn : 3 ≤ n) (w : Word n × Word n) :
    iid n z x y w * leftTest w.1 * rightTest w.2 = success n z x y * uniform n w := by
  by_cases h : w ∈ Set.range pair
  · obtain ⟨s, rfl⟩ := h
    have hl : leftTest (pair s).1 = 1 := by simp [leftTest, pair]
    have hr : rightTest (pair s).2 = 1 := by simp [rightTest, pair]
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    rw [hl, hr, mul_one, mul_one, uniform_pair, pair_mass hn, success]
    field_simp
  rw [uniform, ite_eq_right h, mul_zero]
  by_cases hl : w.1 ∈ Set.range mark
  · by_cases hr : w.2 ∈ Set.range holes
    · obtain ⟨i, hi⟩ := hl
      obtain ⟨j, hj⟩ := hr
      have hw : (mark i, holes j) = w := Prod.ext hi hj
      have h0 : i ≠ j := fun e => h ⟨(j,false), by simpa [pair, e] using hw⟩
      have h1 : i ≠ j+1 := fun e => h ⟨(j,true), by simpa [pair, e] using hw⟩
      rw [← hw, off_cycle h0 h1, zero_mul, zero_mul]
    · simp [rightTest, hr]
  · simp [leftTest, hl]

theorem total_success (hn : 3 ≤ n) :
    (∑ w : Word n × Word n, iid n z x y w * leftTest w.1 * rightTest w.2) =
      success n z x y := by
  simp only [filter_eq hn, ← mul_sum, (uniform_mem hn).2, mul_one]

omit [NeZero n] in
theorem success_pos (hn : 3 ≤ n) (hz : 0 < z) (hx : 0 < x) (hy : 0 < y) :
    0 < success n z x y := by
  have hn' : 0 < n := by omega
  unfold success
  positivity

/-- Any nonnegative function with separate marginal concavity inherits
the value on the uniform cycle, discounted by the exact success mass. -/
theorem transfer (hn : 3 ≤ n) (hz : 0 < z) (hx : 0 < x) (hy : 0 < y)
    (hs : z+x+y = 1) {F : (Word n × Word n → ℝ) → ℝ}
    (hF : ∀ w ∈ laws (Word n × Word n), 0 ≤ F w)
    (hl : MarginalConcave Prod.fst F) (hr : MarginalConcave Prod.snd F) :
    success n z x y * F (uniform n) ≤ F (iid n z x y) := by
  have ha (u : Word n) : leftTest u ∈ Set.Icc (0:ℝ) 1 := by
    unfold leftTest
    split <;> simp
  have hd (v : Word n) : rightTest v ∈ Set.Icc (0:ℝ) 1 := by
    unfold rightTest
    split <;> simp
  exact two_tests (iid_mem n hz.le hx.le hy.le hs) ha hd (uniform_mem hn)
    (success_pos hn hz hx hy) (filter_eq hn) hF hl hr

theorem gold_cell (s : Fin 3) : cell (gold 0) (gold 1) (gold 2) (leftBit s) (rightBit s) =
    gold s := by
  have : s = 0 ∨ s = 1 ∨ s = 2 := by omega
  rcases this with rfl|rfl|rfl <;> rfl

omit [NeZero n] in
theorem gold_success (hn : 3 ≤ n) :
    success n (gold 0) (gold 1) (gold 2) = 2*n * (φ⁻¹ ^ (2*n+1)) := by
  change 2*n * (φ⁻¹ ^ 3 * φ⁻¹ ^ 2 * (φ⁻¹ ^ 2) ^ (n-2)) = _
  rw [← pow_mul, ← pow_add, ← pow_add]
  congr 2
  omega

theorem gold_transfer (hn : 3 ≤ n) {F : (Word n × Word n → ℝ) → ℝ}
    (hF : ∀ w ∈ laws (Word n × Word n), 0 ≤ F w)
    (hl : MarginalConcave Prod.fst F) (hr : MarginalConcave Prod.snd F) :
    (2*n * (φ⁻¹ ^ (2*n+1))) * F (uniform n) ≤ F (iid n (gold 0) (gold 1) (gold 2)) := by
  have hs := gold_mem.2
  rw [Fin.sum_univ_three] at hs
  rw [← gold_success hn]
  exact transfer hn (gold_pos 0) (gold_pos 1) (gold_pos 2) hs hF hl hr

theorem count_pairs (hn : 3 ≤ n) :
    #(univ.image (pair (n := n))) = 2*n := by
  rw [card_image_of_injective _ (pair_injective hn), card_univ, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_bool, Nat.mul_comm]

theorem conditioned (hn : 3 ≤ n) (hz : 0 < z) (hx : 0 < x) (hy : 0 < y)
    (w : Word n × Word n) :
    iid n z x y w * leftTest w.1 * rightTest w.2 / success n z x y = uniform n w := by
  rw [filter_eq hn, mul_div_cancel_left₀ _ (success_pos hn hz hx hy).ne']

theorem gold_sixty_four :
    success 64 (gold 0) (gold 1) (gold 2) = 128 * (φ⁻¹ ^ 129) := by
  rw [gold_success (by decide), show (2 * (64 : ℕ) + 1) = 129 from rfl]
  congr 1
  norm_num

end ATG.B.Cycle
