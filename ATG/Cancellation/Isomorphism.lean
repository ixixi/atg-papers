module

public import ATG.Cancellation.MultiBridge
public import ATG.Cancellation.Recovery

/-! Reversible cancellation with repeated directions over an arbitrary field. -/

@[expose] public section
noncomputable section
namespace ATG.Cancellation

variable {𝕜 I V A B C : Type} [Field 𝕜] [Fintype I]
  [AddCommGroup V] [Module 𝕜 V] [FiniteDimensional 𝕜 V]
  [AddCommGroup A] [Module 𝕜 A] [FiniteDimensional 𝕜 A]
  [AddCommGroup B] [Module 𝕜 B]
  [AddCommGroup C] [Module 𝕜 C] [FiniteDimensional 𝕜 C]
  {X Y : I → V} {R : A →ₗ[𝕜] B →ₗ[𝕜] C}

/-- The two lists may repeat projective directions and need not span.
All three invertible maps can mix their entire legs. -/
theorem mixed_iff_projective_over (hX : ∀ i, X i ≠ 0) (hY : ∀ i, Y i ≠ 0) (hR : R ≠ 0) :
    LocalEquiv (mixed X R) (mixed Y R) ↔ ProjectiveEquivOver 𝕜 X Y := by
  refine ⟨fun h => ?_,fun e => mixed_of_projective e R⟩
  obtain ⟨α,β,γ,he⟩ := h
  obtain ⟨J,hJ,hn,U,hu,σ,hσ⟩ := block_permutation hX hY hR he
  exact recover hX hY U hu γ σ hσ

theorem cancel_local (hX : SimpleOver 𝕜 X) (hY : SimpleOver 𝕜 Y)
    (_hs : Submodule.span 𝕜 (Set.range Y) = ⊤)
    (hR : R ≠ 0) (h : LocalEquiv (mixed X R) (mixed Y R)) : ProjectiveEquivOver 𝕜 X Y :=
  (mixed_iff_projective_over hX.1 hY.1 hR).mp h

theorem mixed_iff_projective (hX : SimpleOver 𝕜 X) (hY : SimpleOver 𝕜 Y)
    (_hs : Submodule.span 𝕜 (Set.range Y) = ⊤) (hR : R ≠ 0) :
    LocalEquiv (mixed X R) (mixed Y R) ↔ ProjectiveEquivOver 𝕜 X Y :=
  mixed_iff_projective_over hX.1 hY.1 hR

end ATG.Cancellation
