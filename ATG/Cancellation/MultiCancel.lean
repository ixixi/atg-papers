module

public import ATG.Cancellation.MultiStrata
public import ATG.Cancellation.Isomorphism

/-! At equal column rank the two counts detect proper degenerations.
With a simple target only the component count is needed. -/

@[expose] public section
noncomputable section
namespace ATG.Cancellation.Multi

open Module LinearMap

variable {I V A B C : Type} [Fintype I]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
  [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
  [AddCommGroup C] [Module ℂ C] [FiniteDimensional ℂ C]
  {X Y : I → V} {R : A →ₗ[ℂ] B →ₗ[ℂ] C}

local notation "D" => Degenerates (mixed X R) (mixed Y R)
local notation "rX" => finrank ℂ (Submodule.span ℂ (Set.range X))
local notation "rY" => finrank ℂ (Submodule.span ℂ (Set.range Y))
local notation "bX" => finrank ℂ (lineAlgebra X)
local notation "bY" => finrank ℂ (lineAlgebra Y)
local notation "ρX" => finrank ℂ (range (tangent (mixed X R)))
local notation "ρY" => finrank ℂ (range (tangent (mixed Y R)))

theorem projective_iff_of_counts (hx : ∀ i, X i ≠ 0) (hy : ∀ i, Y i ≠ 0)
    (hr : R ≠ 0) (he : rX = rY) (hp : count X = count Y) (hb : bX = bY) :
    D ↔ ProjectiveEquiv X Y :=
  ⟨fun d => (mixed_iff_projective_over hx hy hr).mp (local_of_counts hx hy he hp hb d),
    fun e => (mixed_of_projective e R).degenerates⟩

theorem strict_of_not_projective (hx : ∀ i, X i ≠ 0) (hy : ∀ i, Y i ≠ 0)
    (hr : R ≠ 0) (he : rX = rY) (d : D) (hne : ¬ProjectiveEquiv X Y) :
    count X < count Y ∨ bX < bY :=
  proper hx hy hr he d (fun e => hne ((mixed_iff_projective_over hx hy hr).mp e))

theorem strict_simple_target (hx : ∀ i, X i ≠ 0) (hy : Simple Y)
    (hr : R ≠ 0) (he : rX = rY) (d : D) :
    Simple X ∧ ρX = ρY + finrank ℂ (effects R) * (bY - bX) ∧
      (ProjectiveEquiv X Y ∨ bX < bY) := by
  have hp := le_antisymm (count_le hx hy.1 hr d)
    (((simple_iff Y hy.1).mp hy).trans (count_ge X))
  refine ⟨source_simple hx hy hr d, ?_, ?_⟩
  · simpa only [hp, Nat.sub_self, mul_zero, add_zero] using drop hx hy.1 hr he d
  · by_cases hne : ProjectiveEquiv X Y
    · exact Or.inl hne
    · exact Or.inr ((strict_of_not_projective hx hy.1 hr he d hne).resolve_left
        (not_lt.mpr hp.ge))

theorem projective_iff_of_simple_target (hx : ∀ i, X i ≠ 0) (hy : Simple Y)
    (hr : R ≠ 0) (he : rX = rY) (hc : bY ≤ bX ∨ bY ≤ 1) :
    D ↔ ProjectiveEquiv X Y := by
  refine ⟨fun d => ?_, fun e => (mixed_of_projective e R).degenerates⟩
  refine (strict_simple_target hx hy hr he d).2.2.resolve_right (not_lt.mpr ?_)
  rcases hc with hb | hb
  · exact hb
  rcases isEmpty_or_nonempty I with hi | hi
  · have h0 : bY = 0 := Module.finrank_zero_of_subsingleton
    omega
  · have hpos : 0 < bX := by
      rw [finrank_pos_iff, Submodule.nontrivial_iff_ne_bot]
      intro h
      have h1 := lineAlgebra_one X
      rw [h, Submodule.mem_bot] at h1
      exact one_ne_zero h1
    omega

end ATG.Cancellation.Multi
