module

public import ATG.Cancellation.Basic
public import Mathlib.LinearAlgebra.Pi

/-! Three-leg tensors as bilinear maps on the duals of their first two legs. -/

@[expose] public section
noncomputable section
namespace ATG.Cancellation

open scoped TensorProduct

variable {I V A B C : Type}
  [AddCommGroup V] [Module ℂ V] [AddCommGroup A] [Module ℂ A]
  [AddCommGroup B] [Module ℂ B] [AddCommGroup C] [Module ℂ C]

/-- Three independent invertible maps. The first two act on covectors. -/
def LocalEquiv (R S : A →ₗ[ℂ] B →ₗ[ℂ] C) : Prop :=
  ∃ (p : A ≃ₗ[ℂ] A) (q : B ≃ₗ[ℂ] B) (f : C ≃ₗ[ℂ] C),
    ∀ a b, f (R a b) = S (p a) (q b)

variable [Fintype I]

/-- The tensor of a labelled configuration grouped with an arbitrary catalyst. -/
def mixed (X : I → V) (R : A →ₗ[ℂ] B →ₗ[ℂ] C) :
    (I → A) →ₗ[ℂ] (I → B) →ₗ[ℂ] (V ⊗[ℂ] C) :=
  LinearMap.mk₂ ℂ (fun a b => ∑ i, X i ⊗ₜ[ℂ] R (a i) (b i))
    (by intros; simp [TensorProduct.tmul_add, Finset.sum_add_distrib])
    (by intros; simp [TensorProduct.tmul_smul, Finset.smul_sum])
    (by intros; simp [TensorProduct.tmul_add, Finset.sum_add_distrib])
    (by intros; simp [TensorProduct.tmul_smul, Finset.smul_sum])

@[simp] lemma mixed_apply (X : I → V) (R : A →ₗ[ℂ] B →ₗ[ℂ] C) (a : I → A) (b : I → B) :
    mixed X R a b = ∑ i, X i ⊗ₜ[ℂ] R (a i) (b i) := rfl

/-- The labelled configuration tensor without a catalyst. -/
def labelled (X : I → V) : (I → ℂ) →ₗ[ℂ] (I → ℂ) →ₗ[ℂ] V :=
  LinearMap.mk₂ ℂ (fun a b => ∑ i, (a i * b i) • X i)
    (by intros; simp [add_mul, add_smul, Finset.sum_add_distrib])
    (by intros; simp [mul_assoc, smul_smul, Finset.smul_sum])
    (by intros; simp [mul_add, add_smul, Finset.sum_add_distrib])
    (by intros; simp [mul_left_comm, smul_smul, Finset.smul_sum])

/-- Rescale one label space, then transport its labels. -/
def rescaleLabels (σ : Equiv.Perm I) (c : I → ℂ) (hc : ∀ i, c i ≠ 0) :
    (I → A) ≃ₗ[ℂ] (I → A) :=
  (LinearEquiv.piCongrRight (fun i => LinearEquiv.smulOfNeZero ℂ A (c i) (hc i))).trans
    (LinearEquiv.funCongrLeft ℂ A σ.symm)

omit [Fintype I] in
theorem rescaleLabels_apply (σ : Equiv.Perm I) (c : I → ℂ) (hc : ∀ i, c i ≠ 0)
    (a : I → A) (i : I) : rescaleLabels σ c hc a (σ i) = c i • a i := by
  change c (σ.symm (σ i)) • a (σ.symm (σ i)) = _
  rw [σ.symm_apply_apply]

theorem labelled_of_projective {X Y : I → V} (h : ProjectiveEquiv X Y) :
    LocalEquiv (labelled X) (labelled Y) := by
  obtain ⟨σ, e, h⟩ := h
  choose c hc he using h
  refine ⟨rescaleLabels σ c hc, LinearEquiv.funCongrLeft ℂ ℂ σ.symm, e, fun a b => ?_⟩
  change e (∑ i, (a i * b i) • X i) =
    ∑ j, (rescaleLabels σ c hc a j * b (σ.symm j)) • Y j
  rw [map_sum]
  refine (Finset.sum_congr rfl ?_).trans (Equiv.sum_comp σ _)
  intro i _
  rw [map_smul, he i, rescaleLabels_apply, σ.symm_apply_apply, smul_eq_mul, smul_smul,
    mul_comm (a i * b i), mul_assoc]

theorem mixed_of_projective {X Y : I → V} (h : ProjectiveEquiv X Y)
    (R : A →ₗ[ℂ] B →ₗ[ℂ] C) : LocalEquiv (mixed X R) (mixed Y R) := by
  obtain ⟨σ, e, h⟩ := h
  choose c hc he using h
  refine ⟨rescaleLabels σ c hc, LinearEquiv.funCongrLeft ℂ B σ.symm,
    TensorProduct.congr e (LinearEquiv.refl ℂ C), fun a b => ?_⟩
  rw [mixed_apply, mixed_apply, map_sum]
  refine (Finset.sum_congr rfl ?_).trans (Equiv.sum_comp σ _)
  intro i _
  change _ = Y (σ i) ⊗ₜ[ℂ] R (rescaleLabels σ c hc a (σ i)) (b (σ.symm (σ i)))
  rw [TensorProduct.congr_tmul, he i, LinearEquiv.refl_apply, rescaleLabels_apply,
    σ.symm_apply_apply, map_smul, LinearMap.smul_apply, TensorProduct.smul_tmul]

end ATG.Cancellation
