module

public import ATG.Cancellation.MultiBlock

/-! Restriction of central projections to labels and placement on entire directions. -/

@[expose] public section
noncomputable section
namespace ATG.Cancellation

open scoped TensorProduct Classical

variable {𝕜 : Type} [Field 𝕜]
variable {I V A B C : Type}
  [AddCommGroup V] [Module 𝕜 V] [AddCommGroup A] [Module 𝕜 A]
  [AddCommGroup B] [Module 𝕜 B] [AddCommGroup C] [Module 𝕜 C]
  [Fintype I] [DecidableEq I]
  {X : I → V} {R : A →ₗ[𝕜] B →ₗ[𝕜] C}
  {P : Module.End 𝕜 (I → A)} {p : Module.End 𝕜 A}

/-- Commuting with the individual coordinate adjoints forces diagonal action
after evaluation, even when the column directions repeat. -/
theorem central_block (hX : ∀ i, X i ≠ 0) (h : CentralProj (mixed X R) P)
    (i : I) (a : I → A) (b : B) :
    R (P a i) b = R (diagAt i P (a i)) b := by
  have hh : AdjointPair R LinearMap.id LinearMap.id := fun _ _ => rfl
  have hz := h.2.2 _ _ (adjoint_place hh X i) a (Pi.single i b)
  simp only [placeAt_apply, LinearMap.id_apply, Pi.single_eq_same, mixed_single_right] at hz
  exact column_injective (𝕜 := 𝕜) (hX i) hz.symm

theorem central_diag_nonzero (hX : ∀ i, X i ≠ 0) (h : CentralProj (mixed X R) P) (i : I) :
    CentralProj R (diagAt i P) := by
  obtain ⟨Q, hQ⟩ := h.1
  refine ⟨⟨diagAt i Q, fun a b => ?_⟩, fun a b => ?_, fun F G hFG a b => ?_⟩
  · have he := hQ (Pi.single i a) (Pi.single i b)
    rw [mixed_single_right, mixed_single_left] at he
    exact column_injective (𝕜 := 𝕜) (hX i) he
  · have he := h.2.1 (Pi.single i a) (Pi.single i b)
    rw [mixed_single_right, mixed_single_right, central_block hX h i] at he
    exact column_injective (𝕜 := 𝕜) (hX i) he
  · have he := h.2.2 _ _ (adjoint_place hFG X i) (Pi.single i a) (Pi.single i b)
    rw [placeAt_apply, placeAt_apply, Pi.single_eq_same, Pi.single_eq_same,
      mixed_single_right, mixed_single_right] at he
    exact column_injective (𝕜 := 𝕜) (hX i) he

theorem central_diag (hX : SimpleOver 𝕜 X) (h : CentralProj (mixed X R) P) (i : I) :
    CentralProj R (diagAt i P) :=
  central_diag_nonzero hX.1 h i

theorem third_diag_le (X : I → V) (R : A →ₗ[𝕜] B →ₗ[𝕜] C)
    (P : Module.End 𝕜 (I → A)) (i : I) :
    (thirdSupport R (diagAt i P)).map (TensorProduct.mk 𝕜 V C (X i)) ≤
      thirdSupport (mixed X R) P := by
  apply (Submodule.map_span_le _ _ _).mpr
  rintro _ ⟨a, b, rfl⟩
  have he := third_mem (mixed X R) P (Pi.single i a) (Pi.single i b)
  rw [mixed_single_right] at he
  exact he

theorem third_iSup (hX : ∀ i, X i ≠ 0) (h : CentralProj (mixed X R) P) :
    thirdSupport (mixed X R) P =
      ⨆ i, (thirdSupport R (diagAt i P)).map (TensorProduct.mk 𝕜 V C (X i)) := by
  refine le_antisymm ?_ (iSup_le (third_diag_le X R P))
  rw [thirdSupport, Submodule.span_le]
  rintro _ ⟨a,b,rfl⟩
  rw [mixed_apply]
  apply Submodule.sum_mem
  intro i _
  rw [central_block hX h i]
  exact (le_iSup (fun j => (thirdSupport R (diagAt j P)).map
    (TensorProduct.mk 𝕜 V C (X j))) i)
    ⟨_,third_mem R (diagAt i P) (a i) (b i),rfl⟩

theorem third_diag_nonzero (hX : ∀ i, X i ≠ 0) (h : CentralProj (mixed X R) P)
    (hne : thirdSupport (mixed X R) P ≠ ⊥) : ∃ i, thirdSupport R (diagAt i P) ≠ ⊥ := by
  by_contra! hz
  rw [third_iSup hX h] at hne
  exact hne (by simp [hz])

omit [DecidableEq I] in
theorem third_linePlace (X : I → V) (R : A →ₗ[𝕜] B →ₗ[𝕜] C) (p : Module.End 𝕜 A) (i : I) :
    thirdSupport (mixed X R) (linePlace X (X i) p) =
      (thirdSupport R p).map (TensorProduct.mk 𝕜 V C (X i)) := by
  have hi : onLine 𝕜 (X i) (X i) := ⟨1, (one_smul _ _).symm⟩
  apply le_antisymm
  · rw [thirdSupport, Submodule.span_le]
    rintro _ ⟨a,b,rfl⟩
    rw [mixed_apply]
    apply Submodule.sum_mem
    intro j _
    rw [linePlace_apply, lineGate]
    split
    · next h =>
      obtain ⟨t,ht⟩ := h
      rw [ht, TensorProduct.smul_tmul]
      exact ⟨_, (thirdSupport R p).smul_mem t (third_mem R p _ _), rfl⟩
    · simp
  · have hh : diagAt i (linePlace X (X i) p) = p := by
      ext a
      simp [linePlace_apply, lineGate, hi]
    simpa only [hh] using third_diag_le X R (linePlace X (X i) p) i

end ATG.Cancellation
