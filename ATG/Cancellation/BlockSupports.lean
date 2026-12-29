module

public import ATG.Cancellation.BlockAdjoints

/-! Central projections can be restricted to a label or placed in a single label. -/

@[expose] public section
noncomputable section
namespace ATG.Cancellation

open scoped TensorProduct

variable {I V A B C : Type}
  [AddCommGroup V] [Module ℂ V] [AddCommGroup A] [Module ℂ A]
  [AddCommGroup B] [Module ℂ B] [AddCommGroup C] [Module ℂ C]
  [Fintype I] [DecidableEq I]
  {X : I → V} {R : A →ₗ[ℂ] B →ₗ[ℂ] C}
  {P : Module.End ℂ (I → A)} {p : Module.End ℂ A}

theorem central_place (hX : Simple X) (h : CentralProj R p) (i : I) :
    CentralProj (mixed X R) (placeAt i p) := by
  obtain ⟨q, hq⟩ := h.1
  refine ⟨⟨placeAt i q, adjoint_place hq X i⟩, fun a b => ?_, fun F G hFG a b => ?_⟩
  · rw [placeAt_apply, placeAt_apply, Pi.single_eq_same, mixed_single_left, mixed_single_left,
      h.2.1]
  · rw [placeAt_apply, placeAt_apply, mixed_single_left, mixed_single_left, hq,
      adjoint_block_left hX hFG i, ← hq, h.2.2 _ _ (adjoint_diag hX hFG i),
      adjoint_block_right hX hFG i]

theorem central_diag (hX : Simple X) (h : CentralProj (mixed X R) P) (i : I) :
    CentralProj R (diagAt i P) := by
  obtain ⟨Q, hQ⟩ := h.1
  refine ⟨⟨diagAt i Q, adjoint_diag hX hQ i⟩, fun a b => ?_, fun F G hFG a b => ?_⟩
  · have he := h.2.1 (Pi.single i a) (Pi.single i b)
    rw [mixed_single_right, mixed_single_right, adjoint_block_left hX hQ i] at he
    exact column_injective (hX.1 i) he
  · have he := h.2.2 _ _ (adjoint_place hFG X i) (Pi.single i a) (Pi.single i b)
    rw [placeAt_apply, placeAt_apply, Pi.single_eq_same, Pi.single_eq_same,
      mixed_single_right, mixed_single_right] at he
    exact column_injective (hX.1 i) he

theorem third_place (X : I → V) (R : A →ₗ[ℂ] B →ₗ[ℂ] C) (p : Module.End ℂ A) (i : I) :
    thirdSupport (mixed X R) (placeAt i p) =
      (thirdSupport R p).map (TensorProduct.mk ℂ V C (X i)) := by
  unfold thirdSupport
  rw [Submodule.map_span]
  congr 1
  ext z
  constructor
  · rintro ⟨a, b, rfl⟩
    exact ⟨_, ⟨a i, b i, rfl⟩, by rw [placeAt_apply, mixed_single_left]; rfl⟩
  · rintro ⟨_, ⟨a, b, rfl⟩, rfl⟩
    exact ⟨(fun _ => a), (fun _ => b), by rw [placeAt_apply, mixed_single_left]; rfl⟩

theorem third_diag_le (X : I → V) (R : A →ₗ[ℂ] B →ₗ[ℂ] C)
    (P : Module.End ℂ (I → A)) (i : I) :
    (thirdSupport R (diagAt i P)).map (TensorProduct.mk ℂ V C (X i)) ≤
      thirdSupport (mixed X R) P := by
  apply (Submodule.map_span_le _ _ _).mpr
  rintro _ ⟨a, b, rfl⟩
  have he := third_mem (mixed X R) P (Pi.single i a) (Pi.single i b)
  rw [mixed_single_right] at he
  exact he

theorem third_diag_nonzero (hX : Simple X) (h : CentralProj (mixed X R) P)
    (hne : thirdSupport (mixed X R) P ≠ ⊥) : ∃ i, thirdSupport R (diagAt i P) ≠ ⊥ := by
  obtain ⟨Q, hQ⟩ := h.1
  obtain ⟨a, b, hab⟩ := third_ne_bot.mp hne
  by_contra! hz
  apply hab
  rw [mixed_apply]
  apply Finset.sum_eq_zero
  intro i _
  have he := third_mem R (diagAt i P) (a i) (b i)
  rw [hz i, Submodule.mem_bot] at he
  rw [adjoint_block_left hX hQ i, he, TensorProduct.tmul_zero]

end ATG.Cancellation
