module

public import ATG.Cancellation.MultiStrata
public import ATG.Cancellation.GhzCenter

/-! Identifying the adjoint spaces and separating the two cross-block equations. -/

@[expose] public section
noncomputable section
namespace ATG.Cancellation.Multi

open Module LinearMap
open scoped TensorProduct

variable {I A B C V : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [AddCommGroup C] [Module ℂ C] [AddCommGroup V] [Module ℂ V]
    {R : A →ₗ[ℂ] B →ₗ[ℂ] C} {X : I → V}

theorem adjoint_iff (u : End ℂ A × End ℂ B) :
    u ∈ ker (diff R) ↔ AdjointPair R u.1 u.2 := by
  rw [diff_ker]
  exact ⟨fun e a b => LinearMap.congr_fun (LinearMap.congr_fun e a) b,
    fun e => LinearMap.ext fun a => LinearMap.ext fun b => e a b⟩

theorem triple_iff (g : Changes A B C) :
    g ∈ ker (triple R) ↔ ∀ a b, R (g.1 a) b = g.2.2 (R a b) ∧ R a (g.2.1 b) = g.2.2 (R a b) := by
  rw [triple_ker]
  exact ⟨fun ⟨hp,hq⟩ a b => ⟨LinearMap.congr_fun (LinearMap.congr_fun hp a) b,
      LinearMap.congr_fun (LinearMap.congr_fun hq a) b⟩,
    fun h => ⟨LinearMap.ext fun a => LinearMap.ext fun b => (h a b).1,
      LinearMap.ext fun a => LinearMap.ext fun b => (h a b).2⟩⟩

theorem triple_cross [Fintype I] [DecidableEq I] (hx : ∀ i, X i ≠ 0)
    {g : Changes (I → A) (I → B) (V ⊗[ℂ] C)} (hg : g ∈ ker (triple (mixed X R)))
    {i j : I} (hij : i ≠ j) (a : A) (b : B) :
    R (g.1 (Pi.single i a) j) b = 0 ∧ R a (g.2.1 (Pi.single j b) i) = 0 := by
  obtain ⟨h1,h2⟩ := (triple_iff _).mp hg (Pi.single i a) (Pi.single j b)
  have h0 : mixed X R (Pi.single i a) (Pi.single j b) = 0 := by
    rw [Stab.mixed_single_right,Pi.single_eq_of_ne hij.symm]
    simp
  rw [h0,map_zero,Stab.mixed_single_right] at h1
  rw [h0,map_zero,Stab.mixed_single_left] at h2
  constructor
  · apply (show Function.Injective (TensorProduct.mk ℂ V C (X j)) from column_injective (hx j))
    simpa using h1
  · apply (show Function.Injective (TensorProduct.mk ℂ V C (X i)) from column_injective (hx i))
    simpa using h2

theorem simple_formula [Fintype I] [FiniteDimensional ℂ V]
    [FiniteDimensional ℂ A] [FiniteDimensional ℂ B] [FiniteDimensional ℂ C]
    (hx : Simple X) (hs : Submodule.span ℂ (Set.range X) = ⊤) :
    finrank ℂ (ker (tangent (mixed X R))) =
      Fintype.card I ^ 2 * delta R + finrank ℂ V * finrank ℂ C *
        (finrank ℂ V * finrank ℂ C - finrank ℂ V * finrank ℂ (thirdSupport R LinearMap.id)) +
      h R * Fintype.card I + finrank ℂ (effects R) * finrank ℂ (lineAlgebra X) := by
  have hp := le_antisymm ((simple_iff X hx.1).mp hx) (count_ge X)
  rw [tangent_dimension X R hx.1,outputCount,hs,finrank_top,hp]

section Differences

variable [Fintype I] [FiniteDimensional ℂ V] [FiniteDimensional ℂ A]
  [FiniteDimensional ℂ B] [FiniteDimensional ℂ C] {Y : I → V}

local notation "rX" => finrank ℂ (Submodule.span ℂ (Set.range X))
local notation "rY" => finrank ℂ (Submodule.span ℂ (Set.range Y))
local notation "bX" => finrank ℂ (lineAlgebra X)
local notation "bY" => finrank ℂ (lineAlgebra Y)
local notation "ρX" => finrank ℂ (range (tangent (mixed X R)))
local notation "ρY" => finrank ℂ (range (tangent (mixed Y R)))

theorem rank_difference (hx : ∀ i, X i ≠ 0) (hy : ∀ i, Y i ≠ 0)
    (hr : R ≠ 0) (he : rX = rY) (d : Degenerates (mixed X R) (mixed Y R)) :
    ρX - ρY = h R * (count Y - count X) + finrank ℂ (effects R) * (bY - bX) := by
  rw [drop hx hy hr he d,Nat.add_assoc,Nat.add_sub_cancel_left]

theorem simple_difference (hx : ∀ i, X i ≠ 0) (hy : Simple Y)
    (hr : R ≠ 0) (he : rX = rY) (d : Degenerates (mixed X R) (mixed Y R)) :
    ρX - ρY = finrank ℂ (effects R) * (bY - bX) := by
  have hp := le_antisymm (count_le hx hy.1 hr d)
    (((simple_iff Y hy.1).mp hy).trans (count_ge X))
  rw [rank_difference hx hy.1 hr he d,hp,Nat.sub_self,mul_zero,zero_add]

end Differences

theorem diagonal_adjoint [Fintype I] (p : I → End ℂ A) (q : I → End ℂ B)
    (hp : ∀ i, AdjointPair R (p i) (q i)) :
    AdjointPair (mixed X R)
      (LinearMap.pi fun i => (p i).comp (LinearMap.proj i))
      (LinearMap.pi fun i => (q i).comp (LinearMap.proj i)) := by
  intro a b
  rw [mixed_apply,mixed_apply]
  exact Finset.sum_congr rfl (fun i _ => congrArg (TensorProduct.mk ℂ V C (X i)) (hp i (a i) (b i)))

section
variable {U W : Type} [NormedAddCommGroup U] [NormedSpace ℂ U] [FiniteDimensional ℂ U]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]

def adjointEquiv (T : U →ₗ[ℂ] W →ₗ[ℂ] C) :
    ker (diff T) ≃ₗ[ℂ] Moving.adj T where
  toFun p := ⟨(LinearMap.toContinuousLinearMap p.val.1,LinearMap.toContinuousLinearMap p.val.2),
    (adjoint_iff _).mp p.property⟩
  invFun q := ⟨(q.val.1.toLinearMap,q.val.2.toLinearMap),(adjoint_iff _).mpr q.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

end
end ATG.Cancellation.Multi
