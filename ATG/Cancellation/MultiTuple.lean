module

public import ATG.Cancellation.MultiWeight

/-! Repeating the minimum supports by their intrinsic input multiplicities. -/

@[expose] public section
noncomputable section
namespace ATG.Cancellation

open Module
open scoped TensorProduct Classical

variable {𝕜 I V A B C : Type} [Field 𝕜]
  [AddCommGroup V] [Module 𝕜 V] [AddCommGroup A] [Module 𝕜 A]
  [AddCommGroup B] [Module 𝕜 B] [AddCommGroup C] [Module 𝕜 C]
  {R : A →ₗ[𝕜] B →ₗ[𝕜] C}

theorem column_map_le {x y : V} (h : onLine 𝕜 x y) (U : Submodule 𝕜 C) :
    U.map (TensorProduct.mk 𝕜 V C x) ≤ U.map (TensorProduct.mk 𝕜 V C y) := by
  obtain ⟨t,rfl⟩ := h
  rintro _ ⟨z,hz,rfl⟩
  exact ⟨t • z, U.smul_mem t hz,(TensorProduct.smul_tmul _ _ _).symm⟩

theorem slice_column {x y : V} (hx : x ≠ 0) (U : Submodule 𝕜 C)
    (hn : (U.map (TensorProduct.mk 𝕜 V C y)).comap (TensorProduct.mk 𝕜 V C x) ≠ ⊥) :
    U.map (TensorProduct.mk 𝕜 V C x) = U.map (TensorProduct.mk 𝕜 V C y) := by
  obtain ⟨a,ha,ha'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  obtain ⟨b,_,he⟩ := Submodule.mem_map.mp ha
  have hon : onLine 𝕜 x y := onLine_of_tmul ha' he.symm
  obtain ⟨_,ht⟩ := hon
  exact le_antisymm (column_map_le ⟨_,ht⟩ U) (column_map_le
    ((onLine_scale hx ht).mp ⟨1,(one_smul _ _).symm⟩) U)

variable [Fintype I] [FiniteDimensional 𝕜 V] [FiniteDimensional 𝕜 C]
  {X Y : I → V}

theorem supportCount_label (hx : ∀ i, X i ≠ 0) (R : A →ₗ[𝕜] B →ₗ[𝕜] C)
    (U : Finset (Submodule 𝕜 C)) (hu : ∀ W, W ∈ U ↔ MinSupport R W)
    {W : Submodule 𝕜 (V ⊗[𝕜] C)} (hw : MinSupport (mixed X R) W) (i : I) :
    (∑ u : ↥U, if u.val.map (TensorProduct.mk 𝕜 V C (X i)) = W
      then supportCount R u.val else 0) =
      supportCount R (W.comap (TensorProduct.mk 𝕜 V C (X i))) := by
  let f := TensorProduct.mk 𝕜 V C (X i)
  have hf : Function.Injective f := column_injective (hx i)
  by_cases h : W.comap f = ⊥
  · have hn (u : ↥U) : u.val.map f ≠ W := by
      intro he
      apply ((hu _).mp u.property).1
      rw [← he, Submodule.comap_map_eq_of_injective hf] at h
      exact h
    change (∑ u : ↥U, if u.val.map f = W then _ else 0) = supportCount R (W.comap f)
    rw [h]
    simp [hn,supportCount]
  · obtain ⟨j,Z,hZ,rfl⟩ := (minSupport_mixed hx).mp hw
    have he := slice_column (hx i) Z h
    let u : ↥U := ⟨Z,(hu _).mpr hZ⟩
    rw [← he,Submodule.comap_map_eq_of_injective hf,Finset.sum_eq_single u]
    · exact ite_eq_left rfl
    · intro v _ hv
      exact ite_eq_right (fun ht => hv (Subtype.ext (Submodule.map_injective_of_injective hf ht)))
    · simp

variable [FiniteDimensional 𝕜 A]

theorem supportCount_fiber (hx : ∀ i, X i ≠ 0) (R : A →ₗ[𝕜] B →ₗ[𝕜] C)
    (U : Finset (Submodule 𝕜 C)) (hu : ∀ W, W ∈ U ↔ MinSupport R W)
    (W : Submodule 𝕜 (V ⊗[𝕜] C)) :
    Fintype.card {p : I × (Σ u : ↥U, Fin (supportCount R u.val)) //
      p.2.1.val.map (TensorProduct.mk 𝕜 V C (X p.1)) = W} =
      if MinSupport (mixed X R) W then supportCount (mixed X R) W else 0 := by
  rw [Fintype.card_subtype, ← Nat.cast_id (Finset.card _), ← Finset.sum_boole,
    Fintype.sum_prod_type]
  by_cases hw : MinSupport (mixed X R) W
  · rw [ite_eq_left hw,supportCount_mixed hx]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← supportCount_label hx R U hu hw i, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases he : u.val.map (TensorProduct.mk 𝕜 V C (X i)) = W <;> simp [he]
  · rw [ite_eq_right hw]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun u _ => ?_
    exact ite_eq_right fun he => hw ((minSupport_mixed hx).mpr
      ⟨i,_,(hu _).mp u.1.property,he.symm⟩)

end ATG.Cancellation
