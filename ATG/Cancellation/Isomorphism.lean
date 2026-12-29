module

public import ATG.Cancellation.SupportTransport
public import ATG.Cancellation.Recovery

/-! Cancellation of any nonzero catalyst for invertible local transformations. -/

@[expose] public section
noncomputable section
namespace ATG.Cancellation

variable {I V A B C : Type} [Fintype I]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
  [AddCommGroup B] [Module ℂ B]
  [AddCommGroup C] [Module ℂ C] [FiniteDimensional ℂ C]
  {X Y : I → V} {R : A →ₗ[ℂ] B →ₗ[ℂ] C}

theorem cancel_local (hX : Simple X) (hY : Simple Y)
    (hs : Submodule.span ℂ (Set.range Y) = ⊤)
    (hR : R ≠ 0) (h : LocalEquiv (mixed X R) (mixed Y R)) : ProjectiveEquiv X Y := by
  obtain ⟨α, β, γ, he⟩ := h
  obtain ⟨U, hn, hu, σ, hσ⟩ := block_permutation hX hY hR he
  have : Nonempty ↥U := hn.to_subtype
  exact recover hX.1 hY hs (fun u : ↥U => u.val) (fun u => hu _ u.property) γ σ hσ

theorem mixed_iff_projective (hX : Simple X) (hY : Simple Y)
    (hs : Submodule.span ℂ (Set.range Y) = ⊤) (hR : R ≠ 0) :
    LocalEquiv (mixed X R) (mixed Y R) ↔ ProjectiveEquiv X Y :=
  ⟨cancel_local hX hY hs hR, fun h => mixed_of_projective h R⟩

end ATG.Cancellation
