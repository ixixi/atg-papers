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

variable {𝕜 : Type} [Field 𝕜]
variable {I V A B C : Type}
  [AddCommGroup V] [Module 𝕜 V] [AddCommGroup A] [Module 𝕜 A]
  [AddCommGroup B] [Module 𝕜 B] [AddCommGroup C] [Module 𝕜 C]
  {X Y : I → V} {R : A →ₗ[𝕜] B →ₗ[𝕜] C}

theorem column_finrank {x : V} (hx : x ≠ 0) (U : Submodule 𝕜 C) :
    finrank 𝕜 (U.map (TensorProduct.mk 𝕜 V C x)) = finrank 𝕜 U :=
  (Submodule.equivMapOfInjective _ (column_injective hx) U).finrank_eq.symm

/-- Conjugation transports the minimum supports even for a tensor with radicals. -/
theorem minSupport_map {S : A →ₗ[𝕜] B →ₗ[𝕜] C} {U : Submodule 𝕜 C}
    {α : A ≃ₗ[𝕜] A} {β : B ≃ₗ[𝕜] B} {γ : C ≃ₗ[𝕜] C}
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

theorem minSupport_map_iff {S : A →ₗ[𝕜] B →ₗ[𝕜] C} {U : Submodule 𝕜 C}
    {α : A ≃ₗ[𝕜] A} {β : B ≃ₗ[𝕜] B} {γ : C ≃ₗ[𝕜] C}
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


variable [Fintype I] [FiniteDimensional 𝕜 C] [FiniteDimensional 𝕜 V]
  {α : (I → A) ≃ₗ[𝕜] (I → A)} {β : (I → B) ≃ₗ[𝕜] (I → B)}
  {γ : (V ⊗[𝕜] C) ≃ₗ[𝕜] (V ⊗[𝕜] C)}


/-- Minimum supports of a mixed tensor are exactly the individual column blocks,
with no assumptions on the radicals of the catalyst. -/
theorem minSupport_mixed (hX : ∀ i, X i ≠ 0) {W : Submodule 𝕜 (V ⊗[𝕜] C)} :
    MinSupport (mixed X R) W ↔
      ∃ i U, MinSupport R U ∧ W = U.map (TensorProduct.mk 𝕜 V C (X i)) := by
  classical
  have place_ne (i : I) (p : Module.End 𝕜 A) (hn : thirdSupport R p ≠ ⊥) :
      thirdSupport (mixed X R) (linePlace X (X i) p) ≠ ⊥ := by
    rw [third_linePlace]
    intro he
    apply hn
    apply Submodule.map_injective_of_injective (column_injective (𝕜 := 𝕜) (C := C) (hX i))
    simpa using he
  constructor
  · intro hw
    obtain ⟨P, hP, he⟩ := hw.2.1
    obtain ⟨j, hj⟩ := third_diag_nonzero hX hP (he.symm ▸ hw.1)
    have hq := central_diag_nonzero hX hP j
    have hle := third_diag_le X R P j
    rw [he] at hle
    have hmin (p : Module.End 𝕜 A) (hp : CentralProj R p) (hn : thirdSupport R p ≠ ⊥) :
        finrank 𝕜 W ≤ finrank 𝕜 (thirdSupport R p) := by
      have ht := hw.2.2 _ (central_linePlace hX hp (X j)) (place_ne j p hn)
      rwa [third_linePlace, column_finrank (hX j)] at ht
    have heq := Submodule.eq_of_le_of_finrank_le hle
      (by rw [column_finrank (hX j)]; exact hmin _ hq hj)
    refine ⟨j, _, ⟨hj, ⟨_, hq, rfl⟩, ?_⟩, heq.symm⟩
    intro p hp hn
    have ht := hmin p hp hn
    rwa [← heq, column_finrank (hX j)] at ht
  · rintro ⟨i, U, hU, rfl⟩
    obtain ⟨p, hp, he⟩ := hU.2.1
    refine ⟨?_, ⟨linePlace X (X i) p, central_linePlace hX hp (X i), ?_⟩, fun Q hQ hn => ?_⟩
    · rw [← he, ← third_linePlace]
      exact place_ne i p (he.symm ▸ hU.1)
    · rw [third_linePlace, he]
    · obtain ⟨j, hj⟩ := third_diag_nonzero hX hQ hn
      have ht := Submodule.finrank_mono (third_diag_le X R Q j)
      rw [column_finrank (hX j)] at ht
      rw [column_finrank (hX i)]
      exact (hU.2.2 _ (central_diag_nonzero hX hQ j) hj).trans ht


/-- A minimum support in a single source label is sent to a minimum support in a single
target label. The target projection may initially mix every label. -/
theorem minimum_transport (hX : ∀ i, X i ≠ 0) (hY : ∀ i, Y i ≠ 0)
    (h : ∀ a b, γ (mixed X R a b) = mixed Y R (α a) (β b))
    (i : I) {U : Submodule 𝕜 C} (hU : MinSupport R U) :
    ∃ j W, MinSupport R W ∧
      (U.map (TensorProduct.mk 𝕜 V C (X i))).map γ.toLinearMap =
        W.map (TensorProduct.mk 𝕜 V C (Y j)) := by
  exact (minSupport_mixed hY).mp ((minSupport_map_iff h).mpr
    ((minSupport_mixed hX).mpr ⟨i, U, hU, rfl⟩))

end ATG.Cancellation
