module

public import ATG.Cancellation.DegAction
public import ATG.Cancellation.Isomorphism

/-! Cancellation of a one-term degeneration at equal component count. -/

@[expose] public section
noncomputable section
namespace ATG.Cancellation

variable {I V A B C : Type} [Fintype I]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
  [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
  [AddCommGroup C] [Module ℂ C] [FiniteDimensional ℂ C]
  {X Y : I → V} {R : A →ₗ[ℂ] B →ₗ[ℂ] C}

theorem degeneration_iff_projective (hx : Simple X) (hy : Simple Y)
    (hsx : Submodule.span ℂ (Set.range X) = ⊤)
    (hsy : Submodule.span ℂ (Set.range Y) = ⊤)
    (hc : Module.finrank ℂ (lineAlgebra X) = Module.finrank ℂ (lineAlgebra Y)) (hR : R ≠ 0) :
    Degenerates (mixed X R) (mixed Y R) ↔ ProjectiveEquiv X Y :=
  ⟨fun h ↦ cancel_local hx hy hsy hR (mixed_local_of_degenerates hx hy hsx hsy hc h),
    fun h ↦ (mixed_of_projective h R).degenerates⟩

end ATG.Cancellation
