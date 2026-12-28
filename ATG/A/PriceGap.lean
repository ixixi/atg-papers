module

public import ATG.A.Perturbation
public import ATG.Foundations.Triple

/-! Transfer of a logarithmic price gap to all small rational perturbations.
The hypotheses on the two input prices are explicit. -/

@[expose] public section

noncomputable section

namespace ATG.A

variable {r m : ℕ}

def columns (Z : Matrix (Fin r) (Fin m) ℂ) : Triple (Fin m) (Fin m) (Fin r) :=
  fun i j k => if i = j then Z k i else 0

theorem columns_pencil (A V : Matrix (Fin r) (Fin m) ℂ) (t : ℂ) :
    columns (A + t • V) = columns A + t • columns V := by
  funext i j k
  by_cases hij : i = j <;> simp [columns, hij]

def value (f : Evaluation) (A : Matrix (Fin r) (Fin m) ℚ) : ℝ :=
  f (columns (extend ℂ A))

def bits (x : ℝ) := 3 / 2 * Real.logb 2 x

def jump (g : ℝ) := bits ((2 : ℝ) ^ (g / (3 / 2)) - 1)

theorem jump_pos_iff {g : ℝ} (hg : 0 < g) : 0 < jump g ↔ 3 / 2 < g := by
  have hp : 0 < (2 : ℝ) ^ (g / (3 / 2)) - 1 :=
    sub_pos.mpr (Real.one_lt_rpow (by norm_num) (by positivity))
  unfold jump bits
  rw [mul_pos_iff_of_pos_left (by norm_num : 0 < (3 : ℝ) / 2),
    Real.logb_pos_iff (by norm_num) hp, lt_sub_iff_add_lt]
  calc
    (1 + 1 < (2 : ℝ) ^ (g / (3 / 2))) ↔ (2 : ℝ) ^ (1 : ℝ) < 2 ^ (g / (3 / 2)) := by
      norm_num
    _ ↔ _ := by
      rw [Real.rpow_lt_rpow_left_iff (by norm_num : 1 < (2 : ℝ)),
        lt_div_iff₀ (by norm_num : (0 : ℝ) < 3 / 2), one_mul]

theorem jump_lower {g : ℝ} (hg : 3 / 2 ≤ g) : g - 3 / 2 ≤ jump g := by
  have h : (2 : ℝ) ^ (1 : ℝ) ≤ 2 ^ (g / (3 / 2)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  rw [Real.rpow_one] at h
  unfold jump bits
  rw [← div_le_iff₀' (by norm_num : (0 : ℝ) < 3 / 2),
      Real.le_logb_iff_rpow_le (by norm_num) (by linarith)]
  rw [sub_div, div_self (by norm_num : (3 : ℝ) / 2 ≠ 0),
    Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
  linarith

theorem transfer_bits {a v b g : ℝ} (ha : 0 < a) (hv : 0 < v)
    (hg : 0 < g) (hgap : g ≤ bits v - bits a) (ht : v - a ≤ b) :
    0 < b ∧ jump g ≤ bits b - bits a := by
  have hp : 0 < (2 : ℝ) ^ (g / (3 / 2)) - 1 :=
    sub_pos.mpr (Real.one_lt_rpow (by norm_num) (by positivity))
  have h : (2 : ℝ) ^ (g / (3 / 2)) ≤ v / a := by
    rw [← Real.le_logb_iff_rpow_le (by norm_num : 1 < (2 : ℝ)) (div_pos hv ha),
      Real.logb_div hv.ne' ha.ne', div_le_iff₀ (by norm_num : (0 : ℝ) < 3 / 2)]
    unfold bits at hgap
    linarith
  have hab : (2 : ℝ) ^ (g / (3 / 2)) - 1 ≤ b / a := by
    apply (le_div_iff₀ ha).mpr
    rw [sub_mul, one_mul]
    exact le_trans (sub_le_sub_right ((le_div_iff₀ ha).mp h) a) ht
  have hb : 0 < b := by simpa using (lt_div_iff₀ ha).mp (hp.trans_le hab)
  refine ⟨hb, ?_⟩
  unfold jump bits
  rw [← mul_sub, ← Real.logb_div hb.ne' ha.ne']
  exact mul_le_mul_of_nonneg_left (Real.logb_le_logb_of_le (by norm_num) hp hab) (by norm_num)

theorem value_pencil {f : Evaluation} (hm : MonotoneLocal f) (ha : AdditiveBlocks f)
    (A V : Matrix (Fin r) (Fin m) ℚ) {t : ℚ} (ht : t ≠ 0) :
    value f V - value f A ≤ value f (A + t • V) ∧
    value f (A + t • V) ≤ value f V + value f A := by
  unfold value
  rw [extend_pencil, columns_pencil]
  exact pencil_estimate hm ha _ _ (by exact_mod_cast ht)

theorem price_gap {f : Evaluation} (hm : MonotoneLocal f) (ha : AdditiveBlocks f)
    {A V : Matrix (Fin r) (Fin m) ℚ} (hA : 0 < value f A) (hV : 0 < value f V)
    {g : ℝ} (hg : 0 < g) (hgap : g ≤ bits (value f V) - bits (value f A))
    {t : ℚ} (ht : t ≠ 0) :
    0 < value f (A + t • V) ∧
      jump g ≤ bits (value f (A + t • V)) - bits (value f A) :=
  transfer_bits hA hV hg hgap (value_pencil hm ha A V ht).1

/-- One real interval works for every choice of the evaluation and every
admissible input gap. A rational point in that interval always exists. -/
theorem simultaneous_perturbation {A : Matrix (Fin r) (Fin m) ℚ} (hA : Uniform A)
    (V : Matrix (Fin r) (Fin m) ℚ) (N : Matrix (Fin r) (Fin m) ℝ → ℝ)
    (hN : ∀ (u : ℝ), 0 ≤ u → N (u • extend ℝ V) = u * N (extend ℝ V))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧ (∃ t : ℚ, 0 < t ∧ (t : ℝ) < δ) ∧
    ∀ t : ℚ, 0 < t → (t : ℝ) < δ →
      (∀ u : ℝ, 0 ≤ u → u ≤ (t : ℝ) →
        SameSigns (extend ℝ A) (extend ℝ A + u • extend ℝ V) ∧
        N ((extend ℝ A + u • extend ℝ V) - extend ℝ A) < ε) ∧
      Uniform (extend ℂ (A + t • V)) ∧
      ∀ f : Evaluation, MonotoneLocal f → AdditiveBlocks f →
        0 < value f A → 0 < value f V → ∀ g : ℝ, 0 < g →
        g ≤ bits (value f V) - bits (value f A) →
        0 < value f (A + t • V) ∧
        jump g ≤ bits (value f (A + t • V)) - bits (value f A) := by
  obtain ⟨δ, hd, hδε, hs⟩ := small_segment hA V N hN hε
  obtain ⟨q, hq, hq'⟩ := exists_rat_btwn hd
  refine ⟨δ, hd, hδε, ⟨q, by exact_mod_cast hq, hq'⟩, ?_⟩
  intro t ht htd
  refine ⟨fun u hu hut => hs u hu (hut.trans_lt htd), ?_, ?_⟩
  · rw [uniform_extend_iff, ← uniform_extend_iff ℝ, extend_pencil]
    exact (hs _ (by exact_mod_cast ht.le) htd).1.uniform
  · intro f hm ha hA' hV' g hg hgap
    exact price_gap hm ha hA' hV' hg hgap ht.ne'

end ATG.A
