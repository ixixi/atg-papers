module

public import ATG.Cancellation.Isomorphism

/-! Adjoining the scalar multiplication tensor preserves invertible equivalence. -/

@[expose] public section
noncomputable section
namespace ATG.Cancellation

variable {𝕜 : Type} [Field 𝕜] {I V : Type} [Fintype I]
  [AddCommGroup V] [Module 𝕜 V]

theorem scalar_ne_zero (𝕜 : Type) [Field 𝕜] : LinearMap.mul 𝕜 𝕜 ≠ 0 := by
  intro he
  have h := congrArg (fun f : 𝕜 →ₗ[𝕜] 𝕜 →ₗ[𝕜] 𝕜 => f 1 1) he
  simp at h

theorem mixed_scalar (X : I → V) (a b : I → 𝕜) :
    TensorProduct.rid 𝕜 V (mixed X (LinearMap.mul 𝕜 𝕜) a b) = labelledOver 𝕜 X a b := by
  simp [mixed_apply,labelledOver]

theorem scalar_of_labelled {X Y : I → V}
    (h : LocalEquiv (labelledOver 𝕜 X) (labelledOver 𝕜 Y)) :
    LocalEquiv (mixed X (LinearMap.mul 𝕜 𝕜)) (mixed Y (LinearMap.mul 𝕜 𝕜)) := by
  obtain ⟨p,q,f,hf⟩ := h
  refine ⟨p,q,((TensorProduct.rid 𝕜 V).trans f).trans (TensorProduct.rid 𝕜 V).symm,fun a b => ?_⟩
  apply (TensorProduct.rid 𝕜 V).injective
  simp only [LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply,mixed_scalar,hf]

def swapLabels (𝕜 I : Type) [Field 𝕜] : (I → I → 𝕜) ≃ₗ[𝕜] (I → I → 𝕜) where
  toFun a i j := a j i
  invFun a i j := a j i
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem mixed_self_flip (X : I → V) (a b : I → I → 𝕜) :
    TensorProduct.comm 𝕜 V V (mixed X (labelledOver 𝕜 X) a b) =
      mixed X (labelledOver 𝕜 X) (swapLabels 𝕜 I a) (swapLabels 𝕜 I b) := by
  simp only [mixed_apply, labelledOver, LinearMap.mk₂_apply, TensorProduct.tmul_sum,
    map_sum, TensorProduct.comm_tmul, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
  exact Finset.sum_comm

variable [FiniteDimensional 𝕜 V]

theorem labelled_iff_projective {X Y : I → V}
    (hX : ∀ i, X i ≠ 0) (hY : ∀ i, Y i ≠ 0) :
    LocalEquiv (labelledOver 𝕜 X) (labelledOver 𝕜 Y) ↔ ProjectiveEquivOver 𝕜 X Y :=
  ⟨fun h => (mixed_iff_projective_over hX hY (scalar_ne_zero 𝕜)).mp (scalar_of_labelled h),
    labelled_of_projective⟩

end ATG.Cancellation
