module

public import ATG.Types.Entropy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Selection by two endpoint tests, for functions concave under each marginal
perturbation separately. No assumption of joint concavity. -/

@[expose] public section
noncomputable section

namespace ATG.Types

open Finset

variable {E I J : Type*} [Fintype E]

/-- On each fibre, the two nonnegative vectors are proportional whenever they
both have positive mass. This definition also permits empty fibres. -/
def SameConditional (f : E → I) (p q : E → ℝ) : Prop :=
  ∀ e e', f e = f e' → p e * q e' = p e' * q e

/-- Concavity along a change in the marginal of one endpoint. -/
def MarginalConcave (f : E → I) (F : (E → ℝ) → ℝ) : Prop :=
  ∀ p ∈ laws E, ∀ q ∈ laws E, SameConditional f p q →
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      t * F p + (1-t) * F q ≤ F (fun e => t*p e + (1-t)*q e)

variable {p q : E → ℝ} {F : (E → ℝ) → ℝ} {f : E → I} {g : E → J}
  {a : I → ℝ} {d : J → ℝ} {t : ℝ}

theorem thin_mass (hp : p ∈ laws E) (ha : ∀ i, a i ∈ Set.Icc (0 : ℝ) 1)
    (hq : q ∈ laws E) (h : ∀ e, p e * a (f e) = t * q e) : t ≤ 1 := by
  calc
    t = ∑ e, p e * a (f e) := by simp only [h, ← mul_sum, hq.2, mul_one]
    _ ≤ ∑ e, p e := sum_le_sum fun e _ => mul_le_of_le_one_right (hp.1 e) (ha _).2
    _ = 1 := hp.2

/-- A successful branch of a single test. The case of no discarded mass is
treated separately, so no conditional law at a null event is required. -/
theorem one_test (hp : p ∈ laws E) (ha : ∀ i, a i ∈ Set.Icc (0 : ℝ) 1)
    (hq : q ∈ laws E) (ht : 0 < t) (h : ∀ e, p e * a (f e) = t * q e)
    (hF : ∀ w ∈ laws E, 0 ≤ F w) (hc : MarginalConcave f F) : t * F q ≤ F p := by
  have ht1 := thin_mass hp ha hq h
  have he (e : E) : t * q e ≤ p e := by
    rw [← h]
    exact mul_le_of_le_one_right (hp.1 e) (ha _).2
  rcases ht1.eq_or_lt with rfl | hlt
  · simp only [one_mul] at he ⊢
    have eq := (sum_eq_sum_iff_of_le (s := univ) (fun e _ => he e)).mp (hq.2.trans hp.2.symm)
    exact le_of_eq (congrArg F (funext fun e => eq e (mem_univ e)))
  have hpos := sub_pos.mpr hlt
  let w := fun e => (p e - t * q e) / (1-t)
  have hw : w ∈ laws E := by
    refine ⟨fun e => div_nonneg (sub_nonneg.mpr (he e)) hpos.le, ?_⟩
    simp only [w, div_eq_mul_inv, ← sum_mul, sum_sub_distrib, ← mul_sum, hp.2, hq.2,
      mul_one, mul_inv_cancel₀ hpos.ne']
  have hh : SameConditional f q w := by
    intro e e' heq
    have hprod : q e * p e' = q e' * p e := by
      apply mul_left_cancel₀ ht.ne'
      rw [← mul_assoc, ← h, ← mul_assoc t, ← h, heq]
      ring
    unfold w
    rw [← mul_div_assoc, ← mul_div_assoc]
    congr 1
    linear_combination hprod
  have eq : (fun e => t * q e + (1-t)*w e) = p := by
    funext e
    rw [show w e = _ from rfl, mul_div_cancel₀ _ hpos.ne']
    ring
  have hsplit := hc q hq w hw hh t ⟨ht.le,hlt.le⟩
  rw [eq] at hsplit
  exact (le_add_of_nonneg_right (mul_nonneg hpos.le (hF w hw))).trans hsplit

/-- Apply the left test first and the right test to the normalized survivors. -/
theorem two_tests (hp : p ∈ laws E) (ha : ∀ i, a i ∈ Set.Icc (0 : ℝ) 1)
    (hd : ∀ j, d j ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ laws E) (ht : 0 < t)
    (h : ∀ e, p e * a (f e) * d (g e) = t * q e) (hF : ∀ w ∈ laws E, 0 ≤ F w)
    (hf : MarginalConcave f F) (hg : MarginalConcave g F) : t * F q ≤ F p := by
  let s := ∑ e, p e * a (f e)
  have hs : 0 < s := by
    refine ht.trans_le ?_
    calc
      t = ∑ e, p e * a (f e) * d (g e) := by simp only [h, ← mul_sum, hq.2, mul_one]
      _ ≤ s := sum_le_sum fun e _ =>
        mul_le_of_le_one_right (mul_nonneg (hp.1 e) (ha _).1) (hd _).2
  let w := fun e => p e * a (f e) / s
  have hw : w ∈ laws E := by
    refine ⟨fun e => div_nonneg (mul_nonneg (hp.1 e) (ha _).1) hs.le, ?_⟩
    change (∑ e, p e * a (f e) / s) = 1
    simp only [div_eq_mul_inv, ← sum_mul]
    exact mul_inv_cancel₀ hs.ne'
  have h₁ : ∀ e, p e * a (f e) = s * w e := fun e => (mul_div_cancel₀ _ hs.ne').symm
  have h₂ : ∀ e, w e * d (g e) = t / s * q e := by
    intro e
    unfold w
    rw [div_mul_eq_mul_div, h, div_mul_eq_mul_div]
  have hleft := one_test hp ha hw hs h₁ hF hf
  have hright := one_test hw hd hq (div_pos ht hs) h₂ hF hg
  exact le_trans (by simpa only [← mul_assoc, mul_div_cancel₀ _ hs.ne'] using
    mul_le_mul_of_nonneg_left hright hs.le) hleft

end ATG.Types
