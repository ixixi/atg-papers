module

public import ATG.Cancellation.DegRank
public import ATG.Cancellation.DegSupport
public import ATG.Cancellation.Degeneration
public import ATG.Cancellation.DegIdentities

/-! Proper degenerations to a spanning target increase the number of column components. -/

@[expose] public section
noncomputable section
namespace ATG.Cancellation

open Module

variable {I V A B C : Type} [Fintype I]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
  [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
  [AddCommGroup C] [Module ℂ C] [FiniteDimensional ℂ C]
  {X Y : I → V} {R : A →ₗ[ℂ] B →ₗ[ℂ] C}

theorem effects_pos (hR : R ≠ 0) : 0 < finrank ℂ (effects R) := by
  have hr : R ∈ effects R := (mem_effects_iff R R).mpr
    ⟨LinearMap.id, 0, LinearMap.id, fun a b => by simp, fun _ _ => rfl⟩
  apply (finrank_pos_iff (R := ℂ) (M := effects R)).mpr
  rw [Submodule.nontrivial_iff_ne_bot]
  exact fun h => hR (show R ∈ (⊥ : Submodule ℂ (A →ₗ[ℂ] B →ₗ[ℂ] C)) from h ▸ hr)

/-- The balanced formula avoids truncation and does not assume a degeneration. -/
theorem tangent_rank_balance (hx : Simple X) (hy : Simple Y)
    (hsx : Submodule.span ℂ (Set.range X) = ⊤) (hsy : Submodule.span ℂ (Set.range Y) = ⊤)
    (R : A →ₗ[ℂ] B →ₗ[ℂ] C) :
    finrank ℂ (LinearMap.range (tangent (mixed X R))) +
      finrank ℂ (lineAlgebra X) * finrank ℂ (effects R) =
    finrank ℂ (LinearMap.range (tangent (mixed Y R))) +
      finrank ℂ (lineAlgebra Y) * finrank ℂ (effects R) := by
  obtain ⟨d,hd⟩ := Stab.uniform_dimension I V R
  have ha := LinearMap.finrank_range_add_finrank_ker (K := ℂ) (tangent (mixed X R))
  have hb := LinearMap.finrank_range_add_finrank_ker (K := ℂ) (tangent (mixed Y R))
  rw [hd X hx hsx, Nat.mul_comm (finrank ℂ (effects R))] at ha
  rw [hd Y hy hsy, Nat.mul_comm (finrank ℂ (effects R))] at hb
  omega

theorem Degenerates.component_le (h : Degenerates (mixed X R) (mixed Y R))
    (hx : Simple X) (hy : Simple Y) (hsy : Submodule.span ℂ (Set.range Y) = ⊤) (hR : R ≠ 0) :
    finrank ℂ (lineAlgebra X) ≤ finrank ℂ (lineAlgebra Y) := by
  have hr := h.tangent_rank_le
  have hb := tangent_rank_balance hx hy (h.source_spans hR hsy) hsy R
  exact Nat.le_of_mul_le_mul_right (by omega) (effects_pos hR)

theorem Degenerates.rank_drop (h : Degenerates (mixed X R) (mixed Y R))
    (hx : Simple X) (hy : Simple Y) (hsy : Submodule.span ℂ (Set.range Y) = ⊤) (hR : R ≠ 0) :
    finrank ℂ (LinearMap.range (tangent (mixed X R))) =
    finrank ℂ (LinearMap.range (tangent (mixed Y R))) +
      (finrank ℂ (lineAlgebra Y) - finrank ℂ (lineAlgebra X)) * finrank ℂ (effects R) := by
  have hr := h.tangent_rank_le
  have hb := tangent_rank_balance hx hy (h.source_spans hR hsy) hsy R
  rw [Nat.mul_sub_right_distrib]
  omega

theorem Degenerates.strict_components (h : Degenerates (mixed X R) (mixed Y R))
    (hx : Simple X) (hy : Simple Y) (hsy : Submodule.span ℂ (Set.range Y) = ⊤) (hR : R ≠ 0)
    (hp : ¬ ProjectiveEquiv X Y) :
    finrank ℂ (lineAlgebra X) < finrank ℂ (lineAlgebra Y) := by
  refine lt_of_le_of_ne (h.component_le hx hy hsy hR) ?_
  intro he
  exact hp ((degeneration_iff_projective hx hy (h.source_spans hR hsy) hsy he hR).mp h)

/-- A spanning target with at most as many components forces cancellation. -/
theorem degeneration_iff_of_component_le (hx : Simple X) (hy : Simple Y)
    (hsy : Submodule.span ℂ (Set.range Y) = ⊤)
    (hc : finrank ℂ (lineAlgebra Y) ≤ finrank ℂ (lineAlgebra X)) (hR : R ≠ 0) :
    Degenerates (mixed X R) (mixed Y R) ↔ ProjectiveEquiv X Y := by
  refine ⟨fun h => ?_, fun e => (mixed_of_projective e R).degenerates⟩
  by_contra hp
  exact (h.strict_components hx hy hsy hR hp).not_ge hc

theorem degeneration_iff_of_connected (hx : Simple X) (hy : Simple Y)
    (hsy : Submodule.span ℂ (Set.range Y) = ⊤)
    (hc : finrank ℂ (lineAlgebra Y) ≤ 1) (hR : R ≠ 0) :
    Degenerates (mixed X R) (mixed Y R) ↔ ProjectiveEquiv X Y := by
  apply degeneration_iff_of_component_le hx hy hsy _ hR
  rcases isEmpty_or_nonempty I with hi | hi
  · have h0 : finrank ℂ (lineAlgebra Y) = 0 := Module.finrank_zero_of_subsingleton
    omega
  · have hpos : 0 < finrank ℂ (lineAlgebra X) := by
      rw [finrank_pos_iff, Submodule.nontrivial_iff_ne_bot]
      intro h
      have he := lineAlgebra_one X
      rw [h, Submodule.mem_bot] at he
      exact one_ne_zero he
    omega

end ATG.Cancellation
