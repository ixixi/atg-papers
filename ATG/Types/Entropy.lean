module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Finite Shannon entropy and the edge objective, in natural units. -/

@[expose] public section
noncomputable section

namespace ATG.Types

open Finset Real
open scoped Classical

variable {E I J : Type*} [Fintype E] [Fintype I] [Fintype J]

/-- The probability simplex in coordinate form. -/
def laws (E : Type*) [Fintype E] : Set (E → ℝ) :=
  {p | (∀ e, 0 ≤ p e) ∧ ∑ e, p e = 1}

theorem law_le_one {p : E → ℝ} (hp : p ∈ laws E) (e : E) : p e ≤ 1 :=
  hp.2 ▸ single_le_sum (fun a _ => hp.1 a) (mem_univ e)

theorem compact_laws : IsCompact (laws E) := by
  refine (isCompact_Icc (a := (0 : E → ℝ)) (b := 1)).of_isClosed_subset ?_ ?_
  · show IsClosed ({p : E → ℝ | ∀ e, 0 ≤ p e} ∩ {p | ∑ e, p e = 1})
    apply IsClosed.inter
    · rw [Set.ofPred_forall]
      exact isClosed_iInter fun e => isClosed_le continuous_const (continuous_apply e)
    · exact isClosed_eq (continuous_finsetSum _ fun e _ => continuous_apply e) continuous_const
  · exact fun _ hp => ⟨hp.1, law_le_one hp⟩

theorem nonempty_laws [Nonempty E] : (laws E).Nonempty := by
  let e := Classical.arbitrary E
  exact ⟨fun a => if a = e then 1 else 0, fun _ => by dsimp only; split <;> simp, by simp⟩

/-- Entropy with natural logarithms and zero contribution at zero. -/
def entropy (p : E → ℝ) : ℝ := ∑ e, negMulLog (p e)

/-- Push an edge law forward along an endpoint map. -/
def marginal (f : E → I) (p : E → ℝ) (i : I) : ℝ :=
  ∑ e, if f e = i then p e else 0

/-- Half the sum of the two endpoint entropies and the entropy of the edge. -/
def score (l : E → I) (r : E → J) (p : E → ℝ) : ℝ :=
  (entropy p + entropy (marginal l p) + entropy (marginal r p)) / 2

variable {p q : E → ℝ}

theorem marginal_mem (f : E → I) (hp : p ∈ laws E) :
    marginal f p ∈ laws I := by
  constructor
  · intro i
    exact sum_nonneg fun e _ => by split <;> simp [hp.1 e]
  · unfold marginal
    rw [sum_comm]
    simpa using hp.2

omit [Fintype I] in
theorem le_marginal (f : E → I) (hp : p ∈ laws E) (e : E) :
    p e ≤ marginal f p (f e) := by
  unfold marginal
  refine le_trans (b := if f e = f e then p e else 0) (by simp) ?_
  apply single_le_sum (f := fun a => if f a = f e then p a else 0) _ (mem_univ e)
  intro a _
  split <;> simp [hp.1 a]

theorem sum_marginal_mul (f : E → I) (p : E → ℝ) (g : I → ℝ) :
    ∑ i, marginal f p i * g i = ∑ e, p e * g (f e) := by
  simp only [marginal, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  simp

theorem entropy_eq (p : E → ℝ) :
    entropy p = -(∑ e, p e * log (p e)) := by
  simp [entropy, negMulLog_eq_neg]

/-- A tangent bound, including points with zero mass. -/
theorem negMulLog_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : y = 0 → x = 0) :
    negMulLog x ≤ y - x - x * log y := by
  rcases hx.eq_or_lt with hx|hx
  · simpa [← hx]
  have hy' : 0 < y := lt_of_le_of_ne hy (fun he => hx.ne' (hs he.symm))
  have h := mul_le_mul_of_nonneg_left (self_sub_one_le_mul_log (div_nonneg hx.le hy)) hy
  rw [log_div hx.ne' hy'.ne', mul_sub, ← mul_assoc, mul_div_cancel₀ _ hy'.ne'] at h
  rw [negMulLog_eq_neg]
  linarith

theorem negMulLog_lt {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (hne : x ≠ y) :
    negMulLog x < y - x - x * log y := by
  rcases hx.eq_or_lt with hx|hx
  · simpa [← hx]
  have h := mul_lt_mul_of_pos_left (self_sub_one_lt_mul_log (div_nonneg hx.le hy.le)
    (mt (div_eq_one_iff_eq hy.ne').mp hne)) hy
  rw [log_div hx.ne' hy.ne', mul_sub, ← mul_assoc, mul_div_cancel₀ _ hy.ne'] at h
  rw [negMulLog_eq_neg]
  linarith

theorem entropy_le_cross (hp : p ∈ laws E) (hq : q ∈ laws E)
    (hs : ∀ e, q e = 0 → p e = 0) :
    entropy p ≤ -(∑ e, p e * log (q e)) := by
  have h := sum_le_sum (s := univ) fun e _ => negMulLog_le (hp.1 e) (hq.1 e) (hs e)
  rwa [sum_sub_distrib, sum_sub_distrib, hp.2, hq.2, sub_self, zero_sub] at h

theorem entropy_lt_cross (hp : p ∈ laws E) (hq : q ∈ laws E)
    (hs : ∀ e, 0 < q e) (hne : p ≠ q) :
    entropy p < -(∑ e, p e * log (q e)) := by
  obtain ⟨e, he⟩ := Function.ne_iff.mp hne
  have h := sum_lt_sum (s := univ)
    (fun a _ => negMulLog_le (hp.1 a) (hq.1 a) (fun ha => ((hs a).ne' ha).elim))
    ⟨e, mem_univ e, negMulLog_lt (hp.1 e) (hs e) he⟩
  rwa [sum_sub_distrib, sum_sub_distrib, hp.2, hq.2, sub_self, zero_sub] at h

omit [Fintype I] in
/-- A vertex unused under a positive reference law is unused under every law. -/
theorem marginal_support (f : E → I) (hq : q ∈ laws E)
    (h : ∀ e, 0 < q e) (p : E → ℝ) (i : I) (hi : marginal f q i = 0) :
    marginal f p i = 0 := by
  apply sum_eq_zero
  intro e _
  split
  · next he =>
      subst i
      exact (not_lt_of_ge (le_marginal f hq e) (hi.symm ▸ h e)).elim
  · rfl

theorem continuous_entropy : Continuous (entropy (E := E)) := by
  exact continuous_finsetSum _ fun e _ => continuous_negMulLog.comp (continuous_apply e)

omit [Fintype I] in
theorem continuous_marginal (f : E → I) : Continuous (marginal f) := by
  apply continuous_pi
  intro i
  apply continuous_finsetSum
  intro e _
  by_cases h : f e = i
  · simpa only [ite_eq_left h] using (continuous_apply e : Continuous (fun p : E → ℝ => p e))
  · simp only [ite_eq_right h]
    exact continuous_const

theorem continuous_score (l : E → I) (r : E → J) : Continuous (score l r) :=
  ((continuous_entropy.add (continuous_entropy.comp (continuous_marginal l))).add
    (continuous_entropy.comp (continuous_marginal r))).div_const 2

theorem exists_max_score [Nonempty E] (l : E → I) (r : E → J) :
    ∃ p ∈ laws E, IsMaxOn (score l r) (laws E) p :=
  compact_laws.exists_isMaxOn nonempty_laws (continuous_score l r).continuousOn

end ATG.Types
