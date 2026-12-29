module

public import ATG.Cancellation.MultiTuple

/-! Matching the weighted blocks under an arbitrary invertible transformation. -/

@[expose] public section
noncomputable section
namespace ATG.Cancellation

open scoped TensorProduct Classical

variable {𝕜 I V A B C : Type} [Field 𝕜] [Fintype I]
  [AddCommGroup V] [Module 𝕜 V] [FiniteDimensional 𝕜 V]
  [AddCommGroup A] [Module 𝕜 A] [FiniteDimensional 𝕜 A]
  [AddCommGroup B] [Module 𝕜 B]
  [AddCommGroup C] [Module 𝕜 C] [FiniteDimensional 𝕜 C]
  {X Y : I → V} {R : A →ₗ[𝕜] B →ₗ[𝕜] C}
  {α : (I → A) ≃ₗ[𝕜] (I → A)} {β : (I → B) ≃ₗ[𝕜] (I → B)}
  {γ : (V ⊗[𝕜] C) ≃ₗ[𝕜] (V ⊗[𝕜] C)}

/-- Each minimum support is repeated by the dimension it supports in the
left input modulo the left radical. The list is common to the two records. -/
theorem block_permutation (hX : ∀ i, X i ≠ 0) (hY : ∀ i, Y i ≠ 0) (hR : R ≠ 0)
    (h : ∀ a b, γ (mixed X R a b) = mixed Y R (α a) (β b)) :
    ∃ (J : Type) (_ : Fintype J) (_ : Nonempty J) (U : J → Submodule 𝕜 C),
      (∀ u, U u ≠ ⊥) ∧ ∃ σ : Equiv.Perm (I × J), ∀ k,
        ((U k.2).map (TensorProduct.mk 𝕜 V C (X k.1))).map γ.toLinearMap =
          (U (σ k).2).map (TensorProduct.mk 𝕜 V C (Y (σ k).1)) := by
  let T := (minSupport_finite R).toFinset
  have ht (u : Submodule 𝕜 C) : u ∈ T ↔ MinSupport R u := Set.Finite.mem_toFinset _
  obtain ⟨W,hW⟩ := exists_minSupport hR
  let J := Σ t : ↥T, Fin (supportCount R t.val)
  let U (j : J) := j.1.val
  have hj : Nonempty J := ⟨⟨⟨W,(ht W).mpr hW⟩,⟨0,supportCount_pos hW⟩⟩⟩
  let m (Z : I → V) (p : I × J) := (U p.2).map (TensorProduct.mk 𝕜 V C (Z p.1))
  let f (p : I × J) := (m X p).map γ.toLinearMap
  have count (Z : I → V) (hz : ∀ i, Z i ≠ 0) (D : Submodule 𝕜 (V ⊗[𝕜] C)) :
      Fintype.card {p // m Z p = D} =
        if MinSupport (mixed Z R) D then supportCount (mixed Z R) D else 0 :=
    supportCount_fiber hz R T ht D
  have hc (D : Submodule 𝕜 (V ⊗[𝕜] C)) :
      Fintype.card {p // f p = D} = Fintype.card {p // m Y p = D} := by
    let E := D.map γ.symm.toLinearMap
    have he : E.map γ.toLinearMap = D := by simp [E, ← Submodule.map_comp]
    have hx : Fintype.card {p // f p = D} = Fintype.card {p // m X p = E} := by
      rw [Fintype.card_subtype, Fintype.card_subtype]
      congr 1
      apply Finset.filter_congr
      intro p _
      exact ⟨fun hp => Submodule.map_injective_of_injective γ.injective (hp.trans he.symm),
        fun hp => by unfold f; rw [hp,he]⟩
    rw [hx, count X hX, count Y hY, ← he, minSupport_map_iff h, supportCount_transport h]
  let e (D : Submodule 𝕜 (V ⊗[𝕜] C)) := Fintype.equivOfCardEq (hc D)
  exact ⟨J,inferInstance,hj,U,fun u => ((ht _).mp u.1.property).1,
    Equiv.ofFiberEquiv e,fun p => (Equiv.ofFiberEquiv_map e p).symm⟩

end ATG.Cancellation
