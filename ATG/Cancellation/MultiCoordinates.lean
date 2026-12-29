module

public import ATG.Cancellation.MultiGrouped
public import ATG.Cancellation.Bare
public import ATG.Cancellation.DegLimit

/-! The tensor and bilinear descriptions give the same reversible operations
and the same single-sequence degenerations. -/

@[expose] public section
noncomputable section
namespace ATG.Cancellation

open Module Filter
open scoped TensorProduct Topology

variable {I V A B C : Type} [Fintype I]
  [AddCommGroup V] [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

section Field

variable {𝕜 : Type} [Field 𝕜]
  [Module 𝕜 V] [Module 𝕜 A] [Module 𝕜 B] [Module 𝕜 C]
  [FiniteDimensional 𝕜 V] [FiniteDimensional 𝕜 A]
  [FiniteDimensional 𝕜 B] [FiniteDimensional 𝕜 C]

theorem grouped_iff_projective {X Y : I → V} {z : ThreeTensor 𝕜 A B C}
    (hx : ∀ i, X i ≠ 0) (hy : ∀ i, Y i ≠ 0) (hz : z ≠ 0) :
    TensorLocalEquiv (groupedTensor (labelTensor 𝕜 X ⊗ₜ[𝕜] z))
      (groupedTensor (labelTensor 𝕜 Y ⊗ₜ[𝕜] z)) ↔ ProjectiveEquivOver 𝕜 X Y := by
  rw [tensorLocalEquiv_iff,tensorEval_grouped,tensorEval_grouped]
  exact mixed_iff_projective_over hx hy (tensorEval_ne_zero.mpr hz)

theorem labelTensor_iff_projective {X Y : I → V}
    (hx : ∀ i, X i ≠ 0) (hy : ∀ i, Y i ≠ 0) :
    TensorLocalEquiv (labelTensor 𝕜 X) (labelTensor 𝕜 Y) ↔ ProjectiveEquivOver 𝕜 X Y := by
  rw [tensorLocalEquiv_iff,tensorEval_label,tensorEval_label]
  exact labelled_iff_projective hx hy

end Field

variable [Module ℂ V] [Module ℂ A] [Module ℂ B] [Module ℂ C]

def TensorDegenerates (z w : ThreeTensor ℂ A B C) : Prop :=
  ∃ (p : ℕ → End ℂ (Dual ℂ A)) (q : ℕ → End ℂ (Dual ℂ B)) (f : ℕ → End ℂ C),
    ∀ l : Dual ℂ (ThreeTensor ℂ A B C),
      Tendsto (fun n => l (tensorImage (p n) (q n) (f n) z)) atTop (𝓝 (l w))

variable [FiniteDimensional ℂ A] [FiniteDimensional ℂ B] [FiniteDimensional ℂ C]

theorem tensorDegenerates_iff (z w : ThreeTensor ℂ A B C) :
    TensorDegenerates z w ↔ Degenerates (tensorEval z) (tensorEval w) := by
  constructor
  · rintro ⟨p,q,f,h⟩
    choose u hu using fun n => exists_transpose (p n)
    choose v hv using fun n => exists_transpose (q n)
    refine ⟨fun n => (u n,v n,f n),fun l => ?_⟩
    have he (n : ℕ) : imageBy (tensorEval z) (u n,v n,f n) =
        tensorEval (tensorImage (p n) (q n) (f n) z) := by
      ext a b
      exact (tensorEval_image z (p n) (q n) (f n) a (u n a) b (v n b)
        (fun s => hu n s a) (fun t => hv n t b)).symm
    simp_rw [he]
    exact h (l.comp tensorEval)
  · rintro ⟨g,h⟩
    refine ⟨fun n => (g n).1.dualMap,fun n => (g n).2.1.dualMap,fun n => (g n).2.2,fun l => ?_⟩
    let e : ThreeTensor ℂ A B C ≃ₗ[ℂ] (A →ₗ[ℂ] B →ₗ[ℂ] C) := tensorBilinear
    have he (n : ℕ) : imageBy (tensorEval z) (g n) =
        e (tensorImage (g n).1.dualMap (g n).2.1.dualMap (g n).2.2 z) := by
      ext a b
      exact (tensorEval_image z (g n).1.dualMap (g n).2.1.dualMap (g n).2.2
        a ((g n).1 a) b ((g n).2.1 b) (fun _ => rfl) (fun _ => rfl)).symm
    have ht := h (l.comp e.symm.toLinearMap)
    change Tendsto (fun n => l (e.symm (imageBy (tensorEval z) (g n)))) atTop
      (𝓝 (l (e.symm (e w)))) at ht
    simpa only [he,LinearEquiv.symm_apply_apply] using ht

variable [FiniteDimensional ℂ V]

theorem grouped_degenerates_iff (X Y : I → V) (z : ThreeTensor ℂ A B C) :
    TensorDegenerates (groupedTensor (labelTensor ℂ X ⊗ₜ[ℂ] z))
      (groupedTensor (labelTensor ℂ Y ⊗ₜ[ℂ] z)) ↔
    Degenerates (mixed X (tensorEval z)) (mixed Y (tensorEval z)) := by
  rw [tensorDegenerates_iff,tensorEval_grouped,tensorEval_grouped]

theorem labelTensor_degenerates_iff (X Y : I → V) :
    TensorDegenerates (labelTensor ℂ X) (labelTensor ℂ Y) ↔
      Degenerates (labelled X) (labelled Y) := by
  rw [tensorDegenerates_iff,tensorEval_label,tensorEval_label]

end ATG.Cancellation
