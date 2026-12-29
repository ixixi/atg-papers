module

public import ATG.Graphs.Residual

/-! Two-sided bounds under mixtures and the weighted information bound. -/

@[expose] public section
noncomputable section
namespace ATG.Graphs

open ATG.A ATG.Types Filter Topology Real Finset Equiv
open scoped Classical

variable {A I J W : Type} [Fintype A] [Fintype I] [Fintype J] [Fintype W]
  {f : Evaluation} {w : W → ℝ} {q : W → A → ℝ} {p : A → ℝ}

def disclosureInfo (w : W → ℝ) (q : W → A → ℝ) (x : A → I) (p : A → ℝ) :=
  entropy (marginal x p) - ∑ i, w i * entropy (marginal x (q i))

theorem mixture_lower (hf : LocalRules f) (hm : Multiplicative f)
    (x : A → I) (y : A → J) (hw : w ∈ laws W) (hq : ∀ i, q i ∈ laws A)
    (hp : p = ∑ i, w i • q i) :
    -(disclosureInfo w q (pair x y) p - disclosureInfo w q x p) / 2 ≤
      gain f x y p - ∑ i, w i * gain f x y (q i) := by
  have hh : ∑ i, w i * corrected f x y (q i) ≤ corrected f x y p := by
    rw [hp]
    exact (corrected_concave hf hm x y).le_map_sum (fun i _ => hw.1 i) hw.2 (fun i _ => hq i)
  simp only [gain_formula,disclosureInfo,corrected,mul_sub,mul_add,← mul_div_assoc,
    sum_sub_distrib,sum_add_distrib,← sum_div] at *
  linarith only [hh]

theorem mixture_upper (hf : LocalRules f) (hm : Multiplicative f)
    (x : A → I) (y : A → J) (hw : w ∈ laws W) (hq : ∀ i, q i ∈ laws A)
    (hp : p = ∑ i, w i • q i) :
    gain f x y p - ∑ i, w i * gain f x y (q i) ≤
      disclosureInfo w q (pair x y) p - (disclosureInfo w q x p + disclosureInfo w q y p) / 2 := by
  have hh : ∑ i, w i * slack f x y (q i) ≤ slack f x y p := by
    rw [hp]
    exact (slack_concave hf hm x y).le_map_sum (fun i _ => hw.1 i) hw.2 (fun i _ => hq i)
  simp only [gain_formula,disclosureInfo,slack,mul_sub,mul_add,← mul_div_assoc,
    sum_sub_distrib,sum_add_distrib,← sum_div,mul_left_comm (w _) (3/2:ℝ),← mul_sum] at *
  linarith only [hh]

theorem auxiliary_bound (hf : Both f) (x : A → I) (y : A → J)
    (hw : w ∈ laws W) (hq : ∀ i, q i ∈ laws A) (hp : p = ∑ i, w i • q i) :
    gain f x y p ≤ alpha f * (∑ i, w i * information x y (q i)) +
      (disclosureInfo w q (pair x y) p - (disclosureInfo w q x p + disclosureInfo w q y p) / 2) := by
  have h : ∑ i, w i * gain f x y (q i) ≤ alpha f * (∑ i, w i * information x y (q i)) := by
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (gain_bound hf x y (hq i)) (hw.1 i)
  linarith only [h,mixture_upper hf.1.1 hf.1.2 x y hw hq hp]

theorem common_mixture (hf : Both f) (x : A → I) (y : A → J)
    (hw : w ∈ laws W) (hq : ∀ i, q i ∈ laws A) (hp : p = ∑ i, w i • q i)
    (hx : disclosureInfo w q x p = entropy w)
    (hy : disclosureInfo w q y p = entropy w)
    (hj : disclosureInfo w q (pair x y) p = entropy w) :
    gain f x y p = ∑ i, w i * gain f x y (q i) ∧
    information x y p - entropy w = ∑ i, w i * information x y (q i) ∧
    gain f x y p ≤ alpha f * (information x y p - entropy w) := by
  have h₁ := mixture_lower hf.1.1 hf.1.2 x y hw hq hp
  have h₂ := mixture_upper hf.1.1 hf.1.2 x y hw hq hp
  have h₃ := auxiliary_bound hf x y hw hq hp
  rw [hx,hy,hj] at h₂ h₃
  rw [hx,hj] at h₁
  have he : information x y p - entropy w = ∑ i, w i * information x y (q i) := by
    simp only [information,disclosureInfo,mul_sub,mul_add,sum_sub_distrib,sum_add_distrib] at *
    linarith only [hx,hy,hj]
  rw [he]
  exact ⟨by linarith, rfl, by linarith⟩

end ATG.Graphs
