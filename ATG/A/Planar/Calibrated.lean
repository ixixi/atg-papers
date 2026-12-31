module

public import ATG.A.Planar.Rectangle
public import ATG.A.Plane

/-! The calibrated cut formula on the entire sequence of codes used here.
It follows from the weighted swap. No cut formula is required as an input. -/

@[expose] public section
noncomputable section
namespace ATG.A.Network
open scoped Matrix

variable {I : Type} [Fintype I] [DecidableEq I]

def mix (A : Matrix I I ℂ) (X : Four I) : Four I :=
  fun i j u v => ∑ a, ∑ b, A u a * A v b * X i j a b

theorem mix_eval (H : NetworkValue) (X : Four I) (A : Matrix I I ℂ) (s : ℂ) :
    rect H (s • mix A X) ≤ rect H X := by
  have he : fourImage (fun i j => s * delta i j) delta (fun i j => A i j)
      (fun i j => A i j) X = s • mix A X := by
    funext i j u v
    simp [fourImage,mix,delta,ite_mul,mul_ite,Finset.mul_sum,mul_assoc]
  rw [← he]
  exact rect_mono H _ _ _ _ _

theorem mix_inverse (X : Four I) (A B : Matrix I I ℂ) (he : B * A = 1) :
    mix B (mix A X) = X := by
  funext i j u v
  calc
    _ = ∑ a, ∑ b, (B * A) u a * (B * A) v b * X i j a b := by
      simp only [mix, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
      conv_lhs =>
        enter [2,x]
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      conv_lhs =>
        enter [2,a,2,x]
        rw [Finset.sum_comm]
      conv_lhs =>
        enter [2,a]
        rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm]
      refine
        Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      ring
    _ = _ := by simp [he, Matrix.one_apply, ite_mul, mul_ite]

theorem rect_basis (H : NetworkValue) : BasisLaw (rect H) := by
  intro I _ _ X Y A B s he _ hs h
  have h₁ : mix A X = s • Y := by funext i j u v; exact h i j u v
  have h₂ : mix B (s • Y) = s • mix B Y := by
    funext i j u v
    simp only [mix, Pi.smul_apply,smul_eq_mul, Finset.mul_sum]
    simp [mul_left_comm]
  apply le_antisymm
  · have hb := mix_eval H Y B s
    rwa [← h₂, ← h₁, mix_inverse X A B he] at hb
  · have ha := mix_eval H X A s⁻¹
    rwa [h₁,inv_smul_smul₀ hs] at ha

theorem rect_code (H : NetworkValue) (k : ℕ) :
    rect H (codeArray k) = (2:ℝ) ^ (3 * k / width) := by
  have hi := walsh_inverse ℂ k
  rw [← rect_walsh H k]
  symm
  refine rect_basis H _ _ _ _ ((2:ℂ)^k) hi.1 hi.2 (by simp) ?_
  intro a b c d
  rw [transform_fourLeg]
  simp [codeArray, indicator4, mul_ite]

/-- The rank integral and the actual code price coincide for every
linear mean with the prescribed four lengths. -/
theorem calibrated_code (H : NetworkValue) {M : Profile → ℝ} (hm : LineMean M) (k : ℕ) :
    rect H (codeArray k) = (2:ℝ) ^ (M (cutProfile (codeArray k)) / width) := by
  rw [code_integral hm,rect_code]

/-- One finite calibration, sufficient to certify non-vacuity. -/
def calibration (p : Profile) : ℝ :=
  (Real.sqrt 3 - 1)/2 * (p true false false false + p false true false false +
    p false false true false + p false false false true) +
  (2-Real.sqrt 3) * p true false true false + p true true false false

theorem calibration_law : LineMean calibration := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro p q
    simp [calibration]
    ring
  · intro s p
    simp [calibration]
    ring
  · intro p q h
    have h₁ := h true false false false ⟨1,0,0,-1,0,by norm_num,by norm_num [sideOf],
      by norm_num [sideOf],by norm_num [sideOf],by norm_num [sideOf]⟩
    have h₂ := h false true false false ⟨0,1,-1,0,0,by norm_num,by norm_num [sideOf],
      by norm_num [sideOf],by norm_num [sideOf],by norm_num [sideOf]⟩
    have h₃ := h false false true false ⟨0,-1,1,0,0,by norm_num,by norm_num [sideOf],
      by norm_num [sideOf],by norm_num [sideOf],by norm_num [sideOf]⟩
    have h₄ := h false false false true ⟨-1,0,0,1,0,by norm_num,by norm_num [sideOf],
      by norm_num [sideOf],by norm_num [sideOf],by norm_num [sideOf]⟩
    have h₅ := h true false true false ⟨1,0,1,0,0,by norm_num,by norm_num [sideOf],
      by norm_num [sideOf],by norm_num [sideOf],by norm_num [sideOf]⟩
    have h₆ := h true true false false ⟨1,1,0,0,0,by norm_num,by norm_num [sideOf],
      by norm_num [sideOf],by norm_num [sideOf],by norm_num [sideOf]⟩
    rw [calibration,calibration,h₁,h₂,h₃,h₄,h₅,h₆]
  all_goals norm_num [calibration, wireCut]

theorem calibrated_codes (H : NetworkValue) :
    ∃ M, LineMean M ∧ ∀ k : ℕ, rect H (codeArray k) =
      (2:ℝ) ^ (M (cutProfile (codeArray k)) / width) :=
  ⟨calibration,calibration_law,calibrated_code H calibration_law⟩

end ATG.A.Network
