module

public import ATG.Types.Entropy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Characterization of the maximizing law by products of three local masses. -/

@[expose] public section
noncomputable section

namespace ATG.B

open ATG.Types Real Finset Filter Topology
open scoped Classical

variable {E I J : Type*} [Fintype E] [Fintype I] [Fintype J]
  (l : E → I) (r : E → J) {p q : E → ℝ}

/-- The local product at an edge. -/
def weight (p : E → ℝ) (e : E) : ℝ :=
  p e * marginal l p (l e) * marginal r p (r e)

/-- Defined separately to allow zero coordinates in the entropy identity. -/
def logSum (p : E → ℝ) (e : E) : ℝ :=
  log (p e) + log (marginal l p (l e)) + log (marginal r p (r e))

theorem sum_logSum (p q : E → ℝ) :
    (∑ e, p e * logSum l r q e) =
      (∑ e, p e * log (q e)) +
      (∑ i, marginal l p i * log (marginal l q i)) +
      (∑ j, marginal r p j * log (marginal r q j)) := by
  simp only [logSum, mul_add, sum_add_distrib, sum_marginal_mul]

theorem sum_logSum_self (p : E → ℝ) :
    (∑ e, p e * logSum l r p e) = -2 * score l r p := by
  rw [sum_logSum, score, entropy_eq, entropy_eq, entropy_eq]
  ring

omit [Fintype I] [Fintype J] in
theorem log_weight (hp : p ∈ laws E) {e : E} (he : 0 < p e) :
    log (weight l r p e) = logSum l r p e := by
  have hl := he.trans_le (le_marginal l hp e)
  have hr := he.trans_le (le_marginal r hp e)
  rw [weight, log_mul (mul_pos he hl).ne' hr.ne', log_mul he.ne' hl.ne']
  rfl

/-- The strict cross-entropy bound needs strictness only on the edge alphabet. -/
theorem score_lt_cross (hp : p ∈ laws E) (hq : q ∈ laws E)
    (hpos : ∀ e, 0 < q e) (hne : p ≠ q) :
    (∑ e, p e * logSum l r q e) < -2 * score l r p := by
  have hl := entropy_le_cross (marginal_mem l hp) (marginal_mem l hq) (marginal_support l hq hpos p)
  have hr := entropy_le_cross (marginal_mem r hp) (marginal_mem r hq) (marginal_support r hq hpos p)
  rw [sum_logSum, score]
  linarith only [hl, hr, entropy_lt_cross hp hq hpos hne]

/-- Insert mass t at e and divide by the new total mass. -/
def tilt (p : E → ℝ) (e : E) (t : ℝ) (a : E) : ℝ :=
  (p a + if a = e then t else 0) / (1+t)

variable {t : ℝ}

theorem tilt_mem (hp : p ∈ laws E) (e : E) (ht : 0 < t) :
    tilt p e t ∈ laws E := by
  constructor
  · intro a
    unfold tilt
    exact div_nonneg (add_nonneg (hp.1 a) (by split <;> positivity)) (by positivity)
  · simp only [tilt, div_eq_mul_inv, ← sum_mul, sum_add_distrib, hp.2]
    simp [mul_inv_cancel₀ (show 1 + t ≠ 0 by positivity)]

omit [Fintype I] in
theorem marginal_tilt (f : E → I) (p : E → ℝ) (e : E) (t : ℝ) :
    marginal f (tilt p e t) = tilt (marginal f p) (f e) t := by
  funext i
  have step (a : E) :
      (if f a = i then tilt p e t a else 0) =
      ((if f a = i then p a else 0) + if a = e then (if i = f a then t else 0) else 0)
        * (1+t)⁻¹ := by
    by_cases h : f a = i
    · simp [h, tilt, div_eq_mul_inv]
    · simp [h, Ne.symm h]
  unfold marginal
  simp only [step, ← sum_mul, sum_add_distrib, Fintype.sum_ite_eq']
  simp only [tilt, div_eq_mul_inv]

theorem entropy_tilt (hp : p ∈ laws E) (e : E) (ht : 0 < t) :
    entropy p ≤ (1+t) * entropy (tilt p e t) + t * log (tilt p e t e) := by
  have hs : ∀ a, tilt p e t a = 0 → p a = 0 := by
    intro a ha
    have h0 : 0 ≤ (if a = e then t else 0) := by split <;> positivity
    have h1 := (div_eq_zero_iff.mp ha).resolve_right (show 1+t ≠ 0 by positivity)
    linarith [hp.1 a]
  have h := entropy_le_cross hp (tilt_mem hp e ht) hs
  rw [entropy_eq (tilt p e t), mul_neg, mul_sum]
  have calcTerm (a : E) :
      (1+t) * (tilt p e t a * log (tilt p e t a)) =
      p a * log (tilt p e t a) + if a = e then t * log (tilt p e t a) else 0 := by
    rw [← mul_assoc, tilt, mul_div_cancel₀ _ (show 1+t ≠ 0 by positivity), add_mul,
      ite_mul, zero_mul]
  simp only [calcTerm, sum_add_distrib, Fintype.sum_ite_eq']
  linarith only [h]

/-- Before taking a limit, the lower bound already holds at the inserted edge. -/
theorem tilt_bound (hp : p ∈ laws E) (hm : IsMaxOn (score l r) (laws E) p)
    (e : E) (ht : 0 < t) :
    exp (-2 * score l r p) ≤ weight l r (tilt p e t) e := by
  have hl := entropy_tilt (marginal_mem l hp) (l e) ht
  have hr := entropy_tilt (marginal_mem r hp) (r e) ht
  rw [← marginal_tilt] at hl hr
  have ht0 : 0 < tilt p e t e := by
    simp only [tilt, ↓reduceIte]
    exact div_pos (add_pos_of_nonneg_of_pos (hp.1 e) ht) (by positivity)
  have hq := tilt_mem hp e ht
  have hw : 0 < weight l r (tilt p e t) e :=
    mul_pos (mul_pos ht0 (ht0.trans_le (le_marginal l hq e))) (ht0.trans_le (le_marginal r hq e))
  rw [← exp_log hw, exp_le_exp, log_weight l r hq ht0]
  apply le_of_mul_le_mul_left _ ht
  have hx := mul_le_mul_of_nonneg_left (hm hq) (show 0 ≤ 1+t by positivity)
  unfold logSum score at *
  linarith only [hx, hl, hr, entropy_tilt hp e ht]

/-- Continuity of the product suffices even at a zero entry. -/
theorem weight_lower (hp : p ∈ laws E) (hm : IsMaxOn (score l r) (laws E) p) (e : E) :
    exp (-2 * score l r p) ≤ weight l r p e := by
  have h : Tendsto (fun t => weight l r (tilt p e t) e) (𝓝[>] 0) (𝓝 (weight l r p e)) := by
    simp only [weight, marginal_tilt, tilt, ↓reduceIte]
    have h0 : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hv (a : ℝ) : Tendsto (fun t : ℝ => (a+t)/(1+t)) (𝓝[>] 0) (𝓝 a) := by
      simpa only [Pi.div_def, add_zero, div_one] using ((tendsto_const_nhds (x := a)).add h0).div
        ((tendsto_const_nhds (x := (1 : ℝ))).add h0) (by simp)
    exact ((hv _).mul (hv _)).mul (hv _)
  apply ge_of_tendsto h
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact tilt_bound l r hp hm e ht

omit [Fintype I] [Fintype J] in
theorem positive_of_weight (hp : p ∈ laws E) {e : E} (hw : 0 < weight l r p e) :
    0 < p e := by
  refine lt_of_le_of_ne (hp.1 e) (fun he => ?_)
  simp [weight, ← he] at hw

/-- The lower bounds are equalities since the weighted mean of the logarithms
is exactly minus twice the score and every edge has positive mass. -/
theorem optimizer_weights (hp : p ∈ laws E) (hm : IsMaxOn (score l r) (laws E) p) (e : E) :
    0 < p e ∧ weight l r p e = exp (-2 * score l r p) := by
  have hw (a : E) := (exp_pos _).trans_le (weight_lower l r hp hm a)
  have hs (a : E) := positive_of_weight l r hp (hw a)
  have hle (a : E) (_ : a ∈ univ) :
      p a * (-2 * score l r p) ≤ p a * logSum l r p a := by
    apply mul_le_mul_of_nonneg_left _ (hp.1 a)
    rw [← log_weight l r hp (hs a), ← exp_le_exp, exp_log (hw a)]
    exact weight_lower l r hp hm a
  have heq := (sum_eq_sum_iff_of_le hle).mp
    (by rw [← sum_mul, hp.2, one_mul, sum_logSum_self]) e (mem_univ e)
  have hz := mul_left_cancel₀ (hs e).ne' heq
  refine ⟨hs e, ?_⟩
  rw [hz, ← log_weight l r hp (hs e), exp_log (hw e)]

variable {b : ℝ}

omit [Fintype I] [Fintype J] in
theorem logSum_of_constant (hp : p ∈ laws E) (hb : 0 < b) (hw : ∀ e, weight l r p e = b)
    (hq : q ∈ laws E) : (∑ e, q e * logSum l r p e) = log b := by
  have hs (e : E) : 0 < p e := positive_of_weight l r hp (by rwa [hw])
  have h (e : E) : logSum l r p e = log b := by rw [← log_weight l r hp (hs e), hw]
  simp only [h, ← sum_mul, hq.2, one_mul]

/-- A constant positive product certifies both the optimal value and uniqueness. -/
theorem certify (hp : p ∈ laws E) (hb : 0 < b) (hw : ∀ e, weight l r p e = b) :
    score l r p = -(log b) / 2 ∧ ∀ q ∈ laws E, q ≠ p → score l r q < score l r p := by
  have h := logSum_of_constant l r hp hb hw hp
  rw [sum_logSum_self] at h
  constructor
  · linarith
  · intro q hq hne
    have hs (e : E) : 0 < p e := positive_of_weight l r hp (by rwa [hw])
    have hlt := score_lt_cross l r hq hp hs hne
    rw [logSum_of_constant l r hp hb hw hq] at hlt
    linarith

theorem max_score_iff (hp : p ∈ laws E) :
    IsMaxOn (score l r) (laws E) p ↔ ∃ b : ℝ, 0 < b ∧ ∀ e, weight l r p e = b := by
  constructor
  · intro h
    exact ⟨_, exp_pos _, fun e => (optimizer_weights l r hp h e).2⟩
  · rintro ⟨b, hb, hw⟩ q hq
    by_cases h : q = p
    · exact le_of_eq (congrArg (score l r) h)
    · exact ((certify l r hp hb hw).2 q hq h).le

theorem unique_max_score [Nonempty E] :
    ∃! p, p ∈ laws E ∧ IsMaxOn (score l r) (laws E) p := by
  obtain ⟨p, hp, hm⟩ := exists_max_score l r
  refine ⟨p, ⟨hp, hm⟩, ?_⟩
  rintro q ⟨hq, hqmax⟩
  by_contra h
  obtain ⟨b, hb, hw⟩ := (max_score_iff l r hp).mp hm
  exact (not_lt_of_ge (hqmax hp)) ((certify l r hp hb hw).2 q hq h)

end ATG.B
