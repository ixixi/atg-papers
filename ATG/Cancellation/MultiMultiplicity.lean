module

public import ATG.Cancellation.MultiTuple

/-! Projective directions and their multiplicities in the block list. -/

@[expose] public section
noncomputable section
namespace ATG.Cancellation

open scoped TensorProduct Classical

variable {𝕜 I V A B C : Type} [Field 𝕜]
  [AddCommGroup V] [Module 𝕜 V] [AddCommGroup C] [Module 𝕜 C]

theorem column_eq_iff {x y : V} {U W : Submodule 𝕜 C} (hx : x ≠ 0) (hu : U ≠ ⊥) :
    U.map (TensorProduct.mk 𝕜 V C x) = W.map (TensorProduct.mk 𝕜 V C y) ↔
      onLine 𝕜 x y ∧ U = W := by
  have hm (h : onLine 𝕜 x y) :
      W.map (TensorProduct.mk 𝕜 V C x) = W.map (TensorProduct.mk 𝕜 V C y) := by
    obtain ⟨t,ht⟩ := h
    exact le_antisymm (column_map_le ⟨t,ht⟩ W)
      (column_map_le ((onLine_scale hx ht).mp ⟨1,(one_smul _ _).symm⟩) W)
  constructor
  · intro he
    obtain ⟨a,ha,ha'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hu
    have hz := Submodule.mem_map_of_mem (f := TensorProduct.mk 𝕜 V C x) ha
    rw [he] at hz
    obtain ⟨b,_,hb⟩ := Submodule.mem_map.mp hz
    have h : onLine 𝕜 x y := onLine_of_tmul ha' hb.symm
    exact ⟨h, Submodule.map_injective_of_injective (column_injective hx) (he.trans (hm h).symm)⟩
  · rintro ⟨h,rfl⟩
    exact hm h

variable [Fintype I] [AddCommGroup A] [Module 𝕜 A] [FiniteDimensional 𝕜 A]
  [AddCommGroup B] [Module 𝕜 B]

/-- The multiplicity formula holds for every output subspace of the catalyst,
irrespective of minimality or centrality. -/
theorem supportCount_column {X : I → V} (hx : ∀ i, X i ≠ 0) (R : A →ₗ[𝕜] B →ₗ[𝕜] C)
    (y : V) (U : Submodule 𝕜 C) :
    supportCount (mixed X R) (U.map (TensorProduct.mk 𝕜 V C y)) =
      (Finset.univ.filter fun i => onLine 𝕜 (X i) y).card * supportCount R U := by
  rw [supportCount_mixed hx, ← Nat.nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : onLine 𝕜 (X i) y
  · obtain ⟨t,ht⟩ := h
    have he : U.map (TensorProduct.mk 𝕜 V C (X i)) = U.map (TensorProduct.mk 𝕜 V C y) :=
      le_antisymm (column_map_le ⟨t,ht⟩ U)
        (column_map_le ((onLine_scale (hx i) ht).mp ⟨1,(one_smul _ _).symm⟩) U)
    rw [ite_eq_left (show onLine 𝕜 (X i) y from ⟨t,ht⟩), ← he,
      Submodule.comap_map_eq_of_injective (column_injective (hx i))]
  · have he : (U.map (TensorProduct.mk 𝕜 V C y)).comap (TensorProduct.mk 𝕜 V C (X i)) = ⊥ := by
      by_contra hn
      obtain ⟨a,ha,ha'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
      obtain ⟨b,_,hb⟩ := Submodule.mem_map.mp ha
      exact h (onLine_of_tmul ha' hb.symm)
    rw [ite_eq_right h,he,supportCount,Nat.sub_self]

end ATG.Cancellation
