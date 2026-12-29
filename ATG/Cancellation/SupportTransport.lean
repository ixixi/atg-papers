module

public import ATG.Cancellation.BlockSupports
public import ATG.Cancellation.MinSupport
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.RingTheory.TensorProduct.Finite

/-! Transport of the common finite family of central supports. -/

@[expose] public section
noncomputable section
namespace ATG.Cancellation

open Module
open scoped TensorProduct

variable {I V A B C : Type}
  [AddCommGroup V] [Module ℂ V] [AddCommGroup A] [Module ℂ A]
  [AddCommGroup B] [Module ℂ B] [AddCommGroup C] [Module ℂ C]
  {X Y : I → V} {R : A →ₗ[ℂ] B →ₗ[ℂ] C}

theorem column_finrank {x : V} (hx : x ≠ 0) (U : Submodule ℂ C) :
    finrank ℂ (U.map (TensorProduct.mk ℂ V C x)) = finrank ℂ U :=
  (Submodule.equivMapOfInjective _ (column_injective hx) U).finrank_eq.symm

theorem block_unique (hX : Simple X) {i j : I} {U W : Submodule ℂ C}
    (hU : U ≠ ⊥)
    (he : U.map (TensorProduct.mk ℂ V C (X i)) = W.map (TensorProduct.mk ℂ V C (X j))) :
    i = j ∧ U = W := by
  have hij : i = j := by
    by_contra h
    obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU
    have hm := Submodule.mem_map_of_mem (f := TensorProduct.mk ℂ V C (X i)) ha
    rw [he] at hm
    obtain ⟨b, _, hb⟩ := Submodule.mem_map.mp hm
    exact ha0 (column_disjoint hX h hb.symm)
  subst j
  exact ⟨rfl, Submodule.map_injective_of_injective (column_injective (hX.1 i)) he⟩


/-- Conjugation transports the minimum supports even for a tensor with radicals. -/
theorem minSupport_map {S : A →ₗ[ℂ] B →ₗ[ℂ] C} {U : Submodule ℂ C}
    {α : A ≃ₗ[ℂ] A} {β : B ≃ₗ[ℂ] B} {γ : C ≃ₗ[ℂ] C}
    (h : ∀ a b, γ (R a b) = S (α a) (β b)) (hU : MinSupport R U) :
    MinSupport S (U.map γ.toLinearMap) := by
  obtain ⟨p, hp, he⟩ := hU.2.1
  refine ⟨fun hn => hU.1 (by simpa using hn), ⟨α.conj p, central_transport h hp, ?_⟩,
    fun q hq hqn => ?_⟩
  · rw [← he, third_transport h]
  · have hi : ∀ x y, γ.symm (S x y) = R (α.symm x) (β.symm y) := by
      intro x y
      apply γ.injective
      simp [h]
    have hne : thirdSupport R (α.symm.conj q) ≠ ⊥ := by
      rw [← third_transport hi]
      simpa using hqn
    have hle := hU.2.2 _ (central_transport hi hq) hne
    rw [← third_transport hi, γ.symm.finrank_map_eq] at hle
    rwa [γ.finrank_map_eq]

theorem minSupport_map_iff {S : A →ₗ[ℂ] B →ₗ[ℂ] C} {U : Submodule ℂ C}
    {α : A ≃ₗ[ℂ] A} {β : B ≃ₗ[ℂ] B} {γ : C ≃ₗ[ℂ] C}
    (h : ∀ a b, γ (R a b) = S (α a) (β b)) :
    MinSupport S (U.map γ.toLinearMap) ↔ MinSupport R U := by
  refine ⟨fun hu => ?_, minSupport_map h⟩
  have hi : ∀ x y, γ.symm (S x y) = R (α.symm x) (β.symm y) := by
    intro x y
    apply γ.injective
    simp [h]
  have hm := minSupport_map hi hu
  have he : (U.map γ.toLinearMap).map γ.symm.toLinearMap = U := by
    rw [← Submodule.map_comp]
    simp
  rwa [he] at hm


variable [Fintype I] [FiniteDimensional ℂ C] [FiniteDimensional ℂ V]
  {α : (I → A) ≃ₗ[ℂ] (I → A)} {β : (I → B) ≃ₗ[ℂ] (I → B)}
  {γ : (V ⊗[ℂ] C) ≃ₗ[ℂ] (V ⊗[ℂ] C)}


/-- Minimum supports of a mixed tensor are exactly the individual column blocks,
with no assumptions on the radicals of the catalyst. -/
theorem minSupport_mixed (hX : Simple X) {W : Submodule ℂ (V ⊗[ℂ] C)} :
    MinSupport (mixed X R) W ↔
      ∃ i U, MinSupport R U ∧ W = U.map (TensorProduct.mk ℂ V C (X i)) := by
  classical
  have place_ne (i : I) (p : Module.End ℂ A) (hn : thirdSupport R p ≠ ⊥) :
      thirdSupport (mixed X R) (placeAt i p) ≠ ⊥ := by
    rw [third_place]
    intro he
    apply hn
    apply Submodule.map_injective_of_injective (column_injective (C := C) (hX.1 i))
    simpa using he
  constructor
  · intro hw
    obtain ⟨P, hP, he⟩ := hw.2.1
    obtain ⟨j, hj⟩ := third_diag_nonzero hX hP (he.symm ▸ hw.1)
    have hq := central_diag hX hP j
    have hle := third_diag_le X R P j
    rw [he] at hle
    have hmin (p : Module.End ℂ A) (hp : CentralProj R p) (hn : thirdSupport R p ≠ ⊥) :
        finrank ℂ W ≤ finrank ℂ (thirdSupport R p) := by
      have ht := hw.2.2 _ (central_place hX hp j) (place_ne j p hn)
      rwa [third_place, column_finrank (hX.1 j)] at ht
    have heq := Submodule.eq_of_le_of_finrank_le hle
      (by rw [column_finrank (hX.1 j)]; exact hmin _ hq hj)
    refine ⟨j, _, ⟨hj, ⟨_, hq, rfl⟩, ?_⟩, heq.symm⟩
    intro p hp hn
    have ht := hmin p hp hn
    rwa [← heq, column_finrank (hX.1 j)] at ht
  · rintro ⟨i, U, hU, rfl⟩
    obtain ⟨p, hp, he⟩ := hU.2.1
    refine ⟨?_, ⟨placeAt i p, central_place hX hp i, ?_⟩, fun Q hQ hn => ?_⟩
    · rw [← he, ← third_place]
      exact place_ne i p (he.symm ▸ hU.1)
    · rw [third_place, he]
    · obtain ⟨j, hj⟩ := third_diag_nonzero hX hQ hn
      have ht := Submodule.finrank_mono (third_diag_le X R Q j)
      rw [column_finrank (hX.1 j)] at ht
      rw [column_finrank (hX.1 i)]
      exact (hU.2.2 _ (central_diag hX hQ j) hj).trans ht


/-- A minimum support in a single source label is sent to a minimum support in a single
target label. The target projection may initially mix every label. -/
theorem minimum_transport (hX : Simple X) (hY : Simple Y)
    (h : ∀ a b, γ (mixed X R a b) = mixed Y R (α a) (β b))
    (i : I) {U : Submodule ℂ C} (hU : MinSupport R U) :
    ∃ j W, MinSupport R W ∧
      (U.map (TensorProduct.mk ℂ V C (X i))).map γ.toLinearMap =
        W.map (TensorProduct.mk ℂ V C (Y j)) := by
  exact (minSupport_mixed hY).mp ((minSupport_map_iff h).mpr
    ((minSupport_mixed hX).mpr ⟨i, U, hU, rfl⟩))

/-- The common linear equivalence permutes the tensor-product blocks. -/
theorem block_permutation [FiniteDimensional ℂ A] (hX : Simple X) (hY : Simple Y)
    (hR : R ≠ 0)
    (h : ∀ a b, γ (mixed X R a b) = mixed Y R (α a) (β b)) :
    ∃ U : Finset (Submodule ℂ C), U.Nonempty ∧ (∀ u ∈ U, u ≠ ⊥) ∧
      ∃ σ : Equiv.Perm (I × ↥U), ∀ k : I × ↥U,
        (k.2.val.map (TensorProduct.mk ℂ V C (X k.1))).map γ.toLinearMap =
          (σ k).2.val.map (TensorProduct.mk ℂ V C (Y (σ k).1)) := by
  classical
  let U := (minSupport_finite R).toFinset
  have hU (u : Submodule ℂ C) : u ∈ U ↔ MinSupport R u := Set.Finite.mem_toFinset _
  obtain ⟨W, hW⟩ := exists_minSupport hR
  refine ⟨U, ⟨W, (hU W).mpr hW⟩, fun u hu => ((hU u).mp hu).1, ?_⟩
  have he (k : I × ↥U) : ∃ l : I × ↥U,
      (k.2.val.map (TensorProduct.mk ℂ V C (X k.1))).map γ.toLinearMap =
        l.2.val.map (TensorProduct.mk ℂ V C (Y l.1)) := by
    obtain ⟨j, Z, hZ, hz⟩ := minimum_transport hX hY h k.1 ((hU _).mp k.2.property)
    exact ⟨(j, ⟨Z, (hU _).mpr hZ⟩), hz⟩
  choose σ hσ using he
  have hinj : Function.Injective σ := by
    intro k l hkl
    have h' := (hσ k).trans ((congrArg (fun z : I × ↥U =>
        z.2.val.map (TensorProduct.mk ℂ V C (Y z.1))) hkl).trans (hσ l).symm)
    have heq := Submodule.map_injective_of_injective γ.injective h'
    have hkl' := block_unique hX ((hU _).mp k.2.property).1 heq
    exact Prod.ext hkl'.1 (Subtype.ext hkl'.2)
  exact ⟨Equiv.ofBijective σ ((Fintype.bijective_iff_injective_and_card σ).mpr
    ⟨hinj, rfl⟩), hσ⟩

end ATG.Cancellation
