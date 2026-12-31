module

public import ATG.A.CVZ.Bounds
public import Mathlib.Analysis.MeanInequalities

/-! A one-leg balancing inequality, including the boundary of the simplex. -/

@[expose] public section
noncomputable section
namespace ATG.A.CVZ
open Finset Real

variable {I : Type} [Fintype I] {a u m p d : ℝ}

structure Subprob (p : I → ℝ) : Prop where
  pos : ∀ i, 0 ≤ p i
  total : ∑ i, p i ≤ 1

theorem Prob.sub {p : I → ℝ} (h : Prob p) : Subprob p := ⟨h.pos,h.total.le⟩

theorem Subprob.one {p : I → ℝ} (h : Subprob p) (i) : p i ≤ 1 :=
  (single_le_sum (fun j _ => h.pos j) (mem_univ i)).trans h.total

def root (a m : ℝ) := m ^ (a + 1)⁻¹

theorem root_nonneg (a : ℝ) (hm : 0 ≤ m) : 0 ≤ root a m := rpow_nonneg hm _

theorem root_pow (ha : 0 < a) (hm : 0 ≤ m) : root a m ^ (a+1) = m := by
  rw [root, ← rpow_mul hm, inv_mul_cancel₀ (by positivity), rpow_one]

theorem root_pow' (ha : 0 < a) (hm : 0 ≤ m) : root a m ^ a * root a m = m := by
  rw [← rpow_add_one' (root_nonneg a hm) (by linarith : a+1 ≠ 0)]
  exact root_pow ha hm

theorem root_bound (ha : 0 < a) (hm : 0 ≤ m) (hp : 0 < p) :
    (a+1) * root a m ≤ m / p^a + a*p ∧
    ((a+1) * root a m = m / p^a + a*p → m = p^(a+1)) := by
  have hc : 0 < (a+1)⁻¹ := by positivity
  have hv : 0 < a * (a+1)⁻¹ := by positivity
  have hw : (a+1)⁻¹ + a * (a+1)⁻¹ = 1 := by field_simp; ring
  have hz : 0 ≤ m / p ^ a := by positivity
  have he : (m / p ^ a) ^ (a+1)⁻¹ * p ^ (a*(a+1)⁻¹) = root a m := by
    rw [div_rpow hm (by positivity), rpow_mul hp.le,
      div_mul_cancel₀ _ (by positivity)]
    rfl
  have hi := geom_mean_le_arith_mean2_weighted hc.le hv.le hz hp.le hw
  rw [he] at hi
  have hr : (a+1) * ((a+1)⁻¹ * (m/p^a) + a * (a+1)⁻¹ * p) = m / p^a + a*p := by
    field_simp
  refine ⟨(mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ a+1)).trans_eq hr, ?_⟩
  intro h
  have hh := (geom_mean_eq_arith_mean2_weighted_iff_of_pos hc hv hz hp.le hw).mp
    (he.trans (mul_left_cancel₀ (by positivity : a+1 ≠ 0) (h.trans hr.symm)))
  rw [rpow_add hp, rpow_one, mul_comm]
  exact (div_eq_iff (by positivity : p^a ≠ 0)).mp hh

theorem row_balance (ha : 0 < a) {w m : I → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hw₁ : ∑ i, w i = 1) (hm : ∀ i, 0 ≤ m i)
    (hp : 0 ≤ p) (hd : 0 ≤ d) (he : ∑ i, w i * m i = p^a * d) :
    (a+1) * (∑ i, w i * root a (m i)) ≤ d + a*p ∧
    ((a+1) * (∑ i, w i * root a (m i)) = d + a*p →
      d = p ∧ ∀ i, w i ≠ 0 → m i = p^(a+1)) := by
  rcases hp.eq_or_lt with hz|hp
  · subst p
    rw [zero_rpow ha.ne', zero_mul] at he
    have hh := (sum_eq_zero_iff_of_nonneg (s := univ) (fun i _ => mul_nonneg (hw i) (hm i))).mp he
    have hi (i) (hw' : w i ≠ 0) : m i = 0 := (mul_eq_zero.mp (hh i (mem_univ i))).resolve_left hw'
    have ht : ∑ i, w i * root a (m i) = 0 := by
      refine sum_eq_zero fun i _ => ?_
      by_cases h : w i = 0
      · rw [h, zero_mul]
      rw [hi i h, root, zero_rpow (by positivity), mul_zero]
    rw [ht,mul_zero,mul_zero,add_zero,zero_rpow (by positivity : a+1 ≠ 0)]
    exact ⟨hd, fun h => ⟨h.symm,hi⟩⟩
  have hl (i) (_ : i ∈ univ) : w i * ((a+1)*root a (m i)) ≤ w i * (m i/p^a + a*p) :=
    mul_le_mul_of_nonneg_left (root_bound ha (hm i) hp).1 (hw i)
  have hx : ∑ i, w i * ((a+1)*root a (m i)) = (a+1) * ∑ i, w i * root a (m i) := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => mul_left_comm _ _ _
  have hy : ∑ i, w i * (m i/p^a + a*p) = d + a*p := by
    simp only [mul_add, sum_add_distrib, ← mul_div_assoc, ← sum_div, ← sum_mul, hw₁,
      one_mul, he, mul_div_cancel_left₀ _ (by positivity : p^a ≠ 0)]
  refine ⟨hx.ge.trans ((sum_le_sum hl).trans hy.le), ?_⟩
  intro h
  have hh := (sum_eq_sum_iff_of_le hl).mp (hx.trans (h.trans hy.symm))
  have hi (i) (hn : w i ≠ 0) : m i = p^(a+1) :=
    (root_bound ha (hm i) hp).2 (mul_left_cancel₀ hn (hh i (mem_univ i)))
  refine ⟨?_,hi⟩
  have hp' : p^a ≠ 0 := by positivity
  apply mul_left_cancel₀ hp'
  rw [← he, ← rpow_add_one hp.ne']
  conv_rhs => rw [← one_mul (p^(a+1)), ← hw₁, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : w i = 0
  · simp [h]
  rw [hi i h, hw₁]

end ATG.A.CVZ
