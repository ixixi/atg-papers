module

public import ATG.Cancellation.Profiles
public import ATG.Cancellation.InjectiveProfiles

/-! Cancellation of an arbitrary nonempty family of nonzero blocks over any field. -/

@[expose] public section
noncomputable section
namespace ATG.Cancellation

open TensorProduct

variable {𝕜 : Type} [Field 𝕜]
variable {I J V C : Type} [Fintype I] [Fintype J] [Nonempty J]
  [AddCommGroup V] [Module 𝕜 V] [FiniteDimensional 𝕜 V]
  [AddCommGroup C] [Module 𝕜 C]

/-- Neither list has to span. Repeated labels, repeated directions and mixed
dimensions in the auxiliary family are allowed. -/
theorem recover {X Y : I → V} (hx : ∀ i, X i ≠ 0) (hy : ∀ i, Y i ≠ 0)
    (U : J → Submodule 𝕜 C) (hu : ∀ j, U j ≠ ⊥)
    (e : V ⊗[𝕜] C ≃ₗ[𝕜] V ⊗[𝕜] C)
    (σ : Equiv.Perm (I × J))
    (he : ∀ p, ((U p.2).map (TensorProduct.mk 𝕜 V C (X p.1))).map e.toLinearMap =
      (U (σ p).2).map (TensorProduct.mk 𝕜 V C (Y (σ p).1))) :
    ProjectiveEquivOver 𝕜 X Y := by
  classical
  let profile (P : I → V) (a : I → I) (Z : I → V) := weight U Z (P ∘ a)
  have hc := profile_counts (weight U) (fun a : I → I => X ∘ a) (fun a : I → I => Y ∘ a)
    (fun _ => weight_self U hu _) (fun _ => weight_self U hu _) (weight_mono U)
    (invariant_totals hx hy U e σ he)
  have hr (a b r : I → I) (h : profile X a = profile Y b) :
      profile X (a ∘ r) = profile Y (b ∘ r) := by
    have h₁ := (profile_le_iff U hu (X ∘ a) (Y ∘ b)).mp
      (fun Z => (congrFun h Z).le)
    have h₂ := (profile_le_iff U hu (Y ∘ b) (X ∘ a)).mp
      (fun Z => (congrFun h Z).ge)
    exact funext fun Z => le_antisymm ((profile_le_iff U hu _ _).mpr (h₁.precomp r) Z)
      ((profile_le_iff U hu _ _).mpr (h₂.precomp r) Z)
  obtain ⟨τ,hτ⟩ := permutation_profile (profile X) (profile Y) hc hr
  obtain ⟨f,hf⟩ := (profile_eq_iff U hu (X ∘ τ) Y).mp (congrFun hτ)
  refine ⟨τ.symm,f,fun i => ?_⟩
  simpa using hf (τ.symm i)

end ATG.Cancellation
