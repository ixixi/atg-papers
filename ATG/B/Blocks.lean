module

public import ATG.B.Cycle
public import ATG.B.Ternary
public import ATG.B.Value
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Fin

/-! Deterministic selection of a uniform cycle using ternary words. -/

@[expose] public section
noncomputable section

namespace ATG.B.Blocks

open ATG.Types Real Finset Ternary
open scoped goldenRatio Classical

variable {k n : ℕ} {x y z : ℝ}

/-- Each block of three bits has a single mark. -/
def marks (u : Word k) : Cycle.Word (k*3) :=
  fun i => decide ((finProdFinEquiv.symm i).2 = u (finProdFinEquiv.symm i).1)

/-- The right word has holes at all marks of either endpoint. -/
def holes (u v : Word k) : Cycle.Word (k*3) :=
  fun i => !(marks u i || marks v i)

theorem mark_at (u : Word k) (i : Fin k) (b : Letter) :
    marks u (finProdFinEquiv (i,b)) = decide (b = u i) := by simp [marks]

theorem marks_injective : Function.Injective (marks (k := k)) := by
  intro u v h
  funext i
  simpa only [mark_at,decide_eq_true_eq,eq_self,decide_true,true_eq_decide_iff] using
    congrFun h (finProdFinEquiv (i,u i))

theorem compatible {u v w : Word k} (h : Near u v)
    (hc : ∀ i, w i = u i ∨ w i = v i) : w = u ∨ w = v := by
  obtain ⟨i,_,hi⟩ := h
  rcases hc i with he|he
  · left
    funext j
    by_cases hj : j = i
    · exact hj ▸ he
    exact (hc j).elim id (fun e => e.trans (hi j hj).symm)
  right
  funext j
  by_cases hj : j = i
  · exact hj ▸ he
  exact (hc j).elim (fun e => e.trans (hi j hj)) id

theorem holes_eq {u v w r : Word k} (h : Near u v)
    (he : holes w r = holes u v) : w = u ∨ w = v := by
  apply compatible h
  intro i
  by_contra! hn
  have hf := congrFun he (finProdFinEquiv (i,w i))
  simp [holes,mark_at,hn.1,hn.2] at hf

theorem forbidden {u v w : Word k} (h : Near u v) (hu : w ≠ u) (hv : w ≠ v) :
    Cycle.iid (k*3) z x y (marks w,holes u v) = 0 := by
  have hh : ¬ ∀ i, w i = u i ∨ w i = v i := fun hh => (compatible h hh).elim hu hv
  push Not at hh
  obtain ⟨i,hi,hi'⟩ := hh
  apply prod_eq_zero (mem_univ (finProdFinEquiv (i,w i)))
  simp [Cycle.cell,holes,mark_at,hi,hi']

theorem block_mass (a b : Letter) :
    (∏ c : Letter, Cycle.cell z x y (decide (c = a)) (!(decide (c = a) || decide (c = b)))) =
      if a = b then x*y^2 else x*z*y := by
  have h (i : Letter) : i = 0 ∨ i = 1 ∨ i = 2 := by revert i; decide
  rcases h a with rfl|rfl|rfl <;> rcases h b with rfl|rfl|rfl <;>
    simp [Fin.prod_univ_three,Cycle.cell] <;> ring_nf
  simp

theorem pair_mass {u v : Word k} (h : Near u v) :
    Cycle.iid (k*3) z x y (marks u,holes u v) = x^k*z*y^(2*k-1) := by
  obtain ⟨i,hi,hi'⟩ := h
  have hk : 0 < k := Nat.zero_lt_of_lt i.isLt
  let f := fun j : Fin k => if u j = v j then x*y^2 else x*z*y
  have eq : Cycle.iid (k*3) z x y (marks u,holes u v) = ∏ j, f j := by
    unfold Cycle.iid
    rw [← Equiv.prod_comp (finProdFinEquiv (m := k) (n := 3)), Fintype.prod_prod_type]
    apply prod_congr rfl
    intro j _
    simp only [holes,mark_at]
    exact block_mass _ _
  have hr : (∏ j ∈ univ.erase i, f j) = (x*y^2)^(k-1) := by
    rw [prod_congr (rfl : univ.erase i = _) (g := fun _ => x*y^2)
      (fun j hj => ite_eq_left (hi' j (mem_erase.mp hj).1)), prod_const,
      card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
  rw [eq,← mul_prod_erase _ _ (mem_univ i),hr,show f i = x*z*y from ite_eq_right hi,
    mul_pow,← pow_mul,show 2*k-1 = 2*(k-1)+1 by omega,pow_succ,
    show x^k = x^(k-1)*x by rw [← pow_succ, Nat.sub_add_cancel hk]]
  ring

variable [NeZero n] {w : Fin n → Word k}

def left (w : Fin n → Word k) (i : Fin n) := marks (w i)
def right (w : Fin n → Word k) (i : Fin n) := holes (w i) (w (i+1))

omit [NeZero n] in
theorem left_injective (hw : Function.Injective w) : Function.Injective (left w) :=
  fun _ _ h => hw (marks_injective h)

theorem right_injective (hn : 3 ≤ n) (hw : Function.Injective w)
    (h : ∀ i, Near (w i) (w (i+1))) : Function.Injective (right w) := by
  intro i j he
  by_contra hij
  have hi := hw ((holes_eq (h j) (show holes (w i) (w (i+1)) = _ from he)).resolve_left
    (fun e => hij (hw e)))
  have hj := hw ((holes_eq (h i) (show holes (w j) (w (j+1)) = _ from he.symm)).resolve_left
    (fun e => hij (hw e).symm))
  rw [hi] at hj
  exact Cycle.two_steps_ne hn j hj.symm

def pair (w : Fin n → Word k) (s : Fin n × Bool) :=
  (left w (if s.2 then s.1+1 else s.1),right w s.1)

theorem pair_injective (hn : 3 ≤ n) (hw : Function.Injective w)
    (h : ∀ i, Near (w i) (w (i+1))) : Function.Injective (pair w) := by
  rintro ⟨i,b⟩ ⟨j,c⟩ he
  have he' := right_injective hn hw h (show right w i = right w j from congrArg Prod.snd he)
  subst j
  have hh := left_injective hw (show left w (if b then i+1 else i) =
    left w (if c then i+1 else i) from congrArg Prod.fst he)
  cases b <;> cases c <;> simp_all [Cycle.successor_ne hn i,Ne.symm (Cycle.successor_ne hn i)]

theorem pair_iid (h : ∀ i, Near (w i) (w (i+1))) (s : Fin n × Bool) :
    Cycle.iid (k*3) z x y (pair w s) = x^k*z*y^(2*k-1) := by
  obtain ⟨i,b⟩ := s
  cases b
  · exact pair_mass (h i)
  · have he : holes (w i) (w (i+1)) = holes (w (i+1)) (w i) := by
      funext j
      simp [holes,Bool.or_comm]
    change Cycle.iid _ _ _ _ (marks (w (i+1)),holes (w i) (w (i+1))) = _
    rw [he]
    obtain ⟨j,hj,hj'⟩ := h i
    exact pair_mass ⟨j,hj.symm,fun a ha => (hj' a ha).symm⟩

def uniform (w : Fin n → Word k) (u : Cycle.Word (k*3) × Cycle.Word (k*3)) : ℝ :=
  if u ∈ Set.range (pair w) then ((2:ℝ)*n)⁻¹ else 0

theorem uniform_pair (s : Fin n × Bool) :
    uniform w (pair w s) = ((2:ℝ)*n)⁻¹ := by simp [uniform]

theorem uniform_mem (hn : 3 ≤ n) (hw : Function.Injective w)
    (h : ∀ i, Near (w i) (w (i+1))) :
    uniform w ∈ laws (Cycle.Word (k*3) × Cycle.Word (k*3)) := by
  constructor
  · intro u
    unfold uniform
    split <;> positivity
  · have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    rw [← Fintype.sum_of_injective (pair w) (pair_injective hn hw h)
      (fun _ => ((2:ℝ)*n)⁻¹) (uniform w) (fun u hu => by simp [uniform, hu])
      (fun s => (uniform_pair s).symm)]
    rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
    push_cast
    field_simp

def keep {α β : Type*} (a : α → β) (b : β) : ℝ := if b ∈ Set.range a then 1 else 0

def success (n k : ℕ) (z x y : ℝ) : ℝ := (2*n : ℝ) * (x^k*z*y^(2*k-1))

theorem filter_eq (hn : 3 ≤ n) (hw : Function.Injective w)
    (h : ∀ i, Near (w i) (w (i+1))) (u : Cycle.Word (k*3) × Cycle.Word (k*3)) :
    Cycle.iid (k*3) z x y u * keep (left w) u.1 * keep (right w) u.2 =
      success n k z x y * uniform w u := by
  by_cases hu : u ∈ Set.range (pair w)
  · obtain ⟨s, rfl⟩ := hu
    have hl : keep (left w) (pair w s).1 = 1 := by simp [keep, pair]
    have hr : keep (right w) (pair w s).2 = 1 := by simp [keep, pair]
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    rw [hl, hr, mul_one, mul_one, uniform_pair, pair_iid h, success]
    field_simp
  rw [uniform, ite_eq_right hu, mul_zero]
  by_cases hl : u.1 ∈ Set.range (left w)
  · by_cases hr : u.2 ∈ Set.range (right w)
    · obtain ⟨i, hi⟩ := hl
      obtain ⟨j, hj⟩ := hr
      have he : (left w i, right w j) = u := Prod.ext hi hj
      have h0 : w i ≠ w j := fun e => hu ⟨(j,false), by simpa [pair, hw e] using he⟩
      have h1 : w i ≠ w (j+1) := fun e => hu ⟨(j,true), by simpa [pair, hw e] using he⟩
      rw [← he,left,right,forbidden (h j) h0 h1, zero_mul, zero_mul]
    · simp [keep, hr]
  · simp [keep, hl]

omit [NeZero n] in
theorem success_pos (hn : 3 ≤ n) (hz : 0 < z) (hx : 0 < x) (hy : 0 < y) :
    0 < success n k z x y := by
  have : 0 < n := by omega
  unfold success
  positivity

theorem total_success (hn : 3 ≤ n) (hw : Function.Injective w)
    (h : ∀ i, Near (w i) (w (i+1))) :
    (∑ u, Cycle.iid (k*3) z x y u * keep (left w) u.1 * keep (right w) u.2) =
      success n k z x y := by
  simp only [filter_eq hn hw h, ← mul_sum, (uniform_mem hn hw h).2, mul_one]

theorem conditioned (hn : 3 ≤ n) (hw : Function.Injective w)
    (h : ∀ i, Near (w i) (w (i+1))) (hz : 0 < z) (hx : 0 < x) (hy : 0 < y)
    (u : Cycle.Word (k*3) × Cycle.Word (k*3)) :
    Cycle.iid (k*3) z x y u * keep (left w) u.1 * keep (right w) u.2 /
      success n k z x y = uniform w u := by
  rw [filter_eq hn hw h, mul_div_cancel_left₀ _ (success_pos hn hz hx hy).ne']

theorem logarithmic (hn : 3 ≤ n) :
    ∃ w : Fin n → Word (Nat.clog 3 n), Function.Injective w ∧
      ∀ i, Near (w i) (w (i+1)) :=
  pancyclic hn (Nat.le_pow_clog (by decide) n)

omit [NeZero n] in
theorem label_bound {t : ℕ} {v : Fin n → Cycle.Word t} (hv : Function.Injective v) :
    n ≤ 2^t ∧ Nat.clog 2 n ≤ t := by
  have h : n ≤ 2^t := by
    simpa [Cycle.Word,Fintype.card_fun] using Fintype.card_le_of_injective _ hv
  exact ⟨h,Nat.clog_le_of_le_pow h⟩

omit [NeZero n] in
theorem gold_success (hk : 0 < k) :
    success n k (gold 0) (gold 1) (gold 2) = 2*n * (φ⁻¹ ^ (6*k+1)) := by
  change 2*n * ((φ⁻¹ ^ 2) ^ k * φ⁻¹ ^ 3 * (φ⁻¹ ^ 2) ^ (2*k-1)) = _
  rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
  congr 2
  omega

theorem sixty_four : Nat.clog 3 64 * 3 = 12 ∧
    success 64 (Nat.clog 3 64) (gold 0) (gold 1) (gold 2) = 128 * (φ⁻¹ ^ 25) := by
  rw [show Nat.clog 3 64 = 4 by decide, gold_success (by decide)]
  norm_num

theorem sharp (hn : 3 ≤ n) (hw : Function.Injective w)
    (h : ∀ i, Near (w i) (w (i+1))) (hz : 0 < z) (hx : 0 < x) (hy : 0 < y)
    (hs : z + x + y = 1) :
    value Prod.fst Prod.snd (uniform w) (Cycle.iid (k*3) z x y) = success n k z x y := by
  apply deterministic_value (Cycle.iid_mem _ hz.le hx.le hy.le hs) (uniform_mem hn hw h)
    (a := keep (left w)) (b := keep (right w)) _ _ (success_pos hn hz hx hy) (filter_eq hn hw h)
  all_goals intro u; unfold keep; split <;> simp

theorem direct_sharp (hn : 3 ≤ n) (hz : 0 < z) (hx : 0 < x) (hy : 0 < y)
    (hs : z + x + y = 1) :
    value Prod.fst Prod.snd (Cycle.uniform n) (Cycle.iid n z x y) = Cycle.success n z x y := by
  apply deterministic_value (Cycle.iid_mem _ hz.le hx.le hy.le hs) (Cycle.uniform_mem hn)
    (a := Cycle.leftTest) (b := Cycle.rightTest) _ _
    (Cycle.success_pos hn hz hx hy) (Cycle.filter_eq hn)
  · intro u; unfold Cycle.leftTest; split <;> simp
  · intro u; unfold Cycle.rightTest; split <;> simp

theorem transfer (hn : 3 ≤ n) (hw : Function.Injective w)
    (h : ∀ i, Near (w i) (w (i+1))) (hz : 0 < z) (hx : 0 < x) (hy : 0 < y)
    (hs : z + x + y = 1) {F : (Cycle.Word (k*3) × Cycle.Word (k*3) → ℝ) → ℝ}
    (hF : ∀ u ∈ laws (Cycle.Word (k*3) × Cycle.Word (k*3)), 0 ≤ F u)
    (hl : MarginalConcave Prod.fst F) (hr : MarginalConcave Prod.snd F) :
    success n k z x y * F (uniform w) ≤ F (Cycle.iid (k*3) z x y) := by
  rw [← sharp hn hw h hz hx hy hs]
  exact value_transfer (Cycle.iid_mem _ hz.le hx.le hy.le hs) (uniform_mem hn hw h) hF hl hr

theorem numeric_bounds :
    let a := Cycle.success 64 (gold 0) (gold 1) (gold 2)
    let b := success 64 (Nat.clog 3 64) (gold 0) (gold 1) (gold 2)
    1.405 / 10^25 < a ∧ a < 1.406 / 10^25 ∧
    7.629 / 10^4 < b ∧ b < 7.631 / 10^4 ∧ b = φ^104 * a := by
  dsimp only
  rw [Cycle.gold_sixty_four,sixty_four.2]
  have h := inv_pos.mpr goldenRatio_pos
  have hl : 0.618033 < φ⁻¹ := by
    nlinarith [inv_phi_sum]
  have hu : φ⁻¹ < 0.618035 := by
    nlinarith [inv_phi_sum]
  have lo (m : ℕ) := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by norm_num) hl.le m) (by norm_num : (0:ℝ) ≤ 128)
  have hi (m : ℕ) := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ h.le hu.le m) (by norm_num : (0:ℝ) ≤ 128)
  refine ⟨lt_of_lt_of_le ?_ (lo 129),lt_of_le_of_lt (hi 129) ?_,
    lt_of_lt_of_le ?_ (lo 25),lt_of_le_of_lt (hi 25) ?_,?_⟩
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · have hφ := goldenRatio_ne_zero
    rw [show (129:ℕ) = 104+25 by decide,pow_add,inv_pow]
    field_simp

end ATG.B.Blocks
