module

public import ATG.Cancellation.Basic
public import Mathlib.LinearAlgebra.Pi

/-! Three-leg tensors as bilinear maps on the duals of their first two legs. -/

@[expose] public section
noncomputable section
namespace ATG.Cancellation

open scoped TensorProduct

variable {𝕜 : Type} [Field 𝕜]
variable {I V A B C : Type}
  [AddCommGroup V] [Module 𝕜 V] [AddCommGroup A] [Module 𝕜 A]
  [AddCommGroup B] [Module 𝕜 B] [AddCommGroup C] [Module 𝕜 C]

/-- Three independent invertible maps. The first two act on covectors. -/
def LocalEquiv (R S : A →ₗ[𝕜] B →ₗ[𝕜] C) : Prop :=
  ∃ (p : A ≃ₗ[𝕜] A) (q : B ≃ₗ[𝕜] B) (f : C ≃ₗ[𝕜] C),
    ∀ a b, f (R a b) = S (p a) (q b)

variable [Fintype I]

/-- The tensor of a labelled configuration grouped with an arbitrary catalyst. -/
def mixed (X : I → V) (R : A →ₗ[𝕜] B →ₗ[𝕜] C) :
    (I → A) →ₗ[𝕜] (I → B) →ₗ[𝕜] (V ⊗[𝕜] C) :=
  LinearMap.mk₂ 𝕜 (fun a b => ∑ i, X i ⊗ₜ[𝕜] R (a i) (b i))
    (by intros; simp [TensorProduct.tmul_add, Finset.sum_add_distrib])
    (by intros; simp [TensorProduct.tmul_smul, Finset.smul_sum])
    (by intros; simp [TensorProduct.tmul_add, Finset.sum_add_distrib])
    (by intros; simp [TensorProduct.tmul_smul, Finset.smul_sum])

@[simp] lemma mixed_apply (X : I → V) (R : A →ₗ[𝕜] B →ₗ[𝕜] C) (a : I → A) (b : I → B) :
    mixed X R a b = ∑ i, X i ⊗ₜ[𝕜] R (a i) (b i) := rfl

variable (𝕜) in
/-- The labelled configuration tensor without a catalyst. -/
def labelledOver (X : I → V) : (I → 𝕜) →ₗ[𝕜] (I → 𝕜) →ₗ[𝕜] V :=
  LinearMap.mk₂ 𝕜 (fun a b => ∑ i, (a i * b i) • X i)
    (by intros; simp [add_mul, add_smul, Finset.sum_add_distrib])
    (by intros; simp [mul_assoc, smul_smul, Finset.smul_sum])
    (by intros; simp [mul_add, add_smul, Finset.sum_add_distrib])
    (by intros; simp [mul_left_comm, smul_smul, Finset.smul_sum])

/-- The complex labelled tensor. -/
abbrev labelled {W : Type} [AddCommGroup W] [Module ℂ W] (X : I → W) :=
  labelledOver ℂ X

/-- Rescale one label space, then transport its labels. -/
def rescaleLabels (σ : Equiv.Perm I) (c : I → 𝕜) (hc : ∀ i, c i ≠ 0) :
    (I → A) ≃ₗ[𝕜] (I → A) :=
  (LinearEquiv.piCongrRight (fun i => LinearEquiv.smulOfNeZero 𝕜 A (c i) (hc i))).trans
    (LinearEquiv.funCongrLeft 𝕜 A σ.symm)

omit [Fintype I] in
theorem rescaleLabels_apply (σ : Equiv.Perm I) (c : I → 𝕜) (hc : ∀ i, c i ≠ 0)
    (a : I → A) (i : I) : rescaleLabels σ c hc a (σ i) = c i • a i := by
  change c (σ.symm (σ i)) • a (σ.symm (σ i)) = _
  rw [σ.symm_apply_apply]

theorem labelled_of_projective {X Y : I → V} (h : ProjectiveEquivOver 𝕜 X Y) :
    LocalEquiv (labelledOver 𝕜 X) (labelledOver 𝕜 Y) := by
  obtain ⟨σ, e, h⟩ := h
  choose c hc he using h
  refine ⟨rescaleLabels σ c hc, LinearEquiv.funCongrLeft 𝕜 𝕜 σ.symm, e, fun a b => ?_⟩
  change e (∑ i, (a i * b i) • X i) =
    ∑ j, (rescaleLabels σ c hc a j * b (σ.symm j)) • Y j
  rw [map_sum]
  refine (Finset.sum_congr rfl ?_).trans (Equiv.sum_comp σ _)
  intro i _
  rw [map_smul, he i, rescaleLabels_apply, σ.symm_apply_apply, smul_eq_mul, smul_smul,
    mul_comm (a i * b i), mul_assoc]

theorem mixed_of_projective {X Y : I → V} (h : ProjectiveEquivOver 𝕜 X Y)
    (R : A →ₗ[𝕜] B →ₗ[𝕜] C) : LocalEquiv (mixed X R) (mixed Y R) := by
  obtain ⟨σ, e, h⟩ := h
  choose c hc he using h
  refine ⟨rescaleLabels σ c hc, LinearEquiv.funCongrLeft 𝕜 B σ.symm,
    TensorProduct.congr e (LinearEquiv.refl 𝕜 C), fun a b => ?_⟩
  rw [mixed_apply, mixed_apply, map_sum]
  refine (Finset.sum_congr rfl ?_).trans (Equiv.sum_comp σ _)
  intro i _
  change _ = Y (σ i) ⊗ₜ[𝕜] R (rescaleLabels σ c hc a (σ i)) (b (σ.symm (σ i)))
  rw [TensorProduct.congr_tmul, he i, LinearEquiv.refl_apply, rescaleLabels_apply,
    σ.symm_apply_apply, map_smul, LinearMap.smul_apply, TensorProduct.smul_tmul]

end ATG.Cancellation
