module

public import ATG.Cancellation.GhzDet
public import ATG.Cancellation.Probe
public import Mathlib.Analysis.Normed.Ring.Units

/-! Finite-dimensional limits, expressed without fixing a norm on the record spaces. -/

@[expose] public section
noncomputable section
namespace ATG.Cancellation

open Module Filter
open scoped Topology

variable {E F G : Type} [AddCommGroup E] [Module ℂ E]
  [AddCommGroup F] [Module ℂ F] [AddCommGroup G] [Module ℂ G]

/-- Convergence tested against all linear functionals. -/
def FrameLimit (u : ℕ → E) (x : E) : Prop :=
  ∀ l : Dual ℂ E, Tendsto (fun n => l (u n)) atTop (𝓝 (l x))

theorem FrameLimit.map {u : ℕ → E} {x : E} (h : FrameLimit u x) (f : E →ₗ[ℂ] F) :
    FrameLimit (fun n => f (u n)) (f x) :=
  fun l => h (l.comp f)

theorem FrameLimit.tendsto {T : Type} [NormedAddCommGroup T] [NormedSpace ℂ T]
    [FiniteDimensional ℂ T] {u : ℕ → T} {x : T} (h : FrameLimit u x) :
    Tendsto u atTop (𝓝 x) := by
  let e := (finBasis ℂ T).equivFun
  have he : Tendsto (fun n => e (u n)) atTop (𝓝 (e x)) :=
    tendsto_pi_nhds.mpr fun i => h ((LinearMap.proj i).comp e.toLinearMap)
  have hc : Continuous e.symm := e.symm.toLinearMap.continuous_of_finiteDimensional
  simpa only [Function.comp_def, LinearEquiv.symm_apply_apply] using
    (hc.tendsto _).comp he

variable [FiniteDimensional ℂ E]

theorem FrameLimit.pointwise {u : ℕ → E →ₗ[ℂ] F} {x : E →ₗ[ℂ] F}
    (h : ∀ v, FrameLimit (fun n => u n v) (x v)) : FrameLimit u x := by
  let B := finBasis ℂ E
  let S (b : Fin (finrank ℂ E)) : F →ₗ[ℂ] E →ₗ[ℂ] F := LinearMap.smulRightₗ (B.coord b)
  have hs (m : E →ₗ[ℂ] F) : (∑ b, S b (m (B b))) = m := by
    ext v
    simp only [LinearMap.sum_apply, S, LinearMap.smulRightₗ_apply, LinearMap.smulRight_apply,
      Basis.coord_apply, ← map_smul, ← map_sum, Basis.sum_repr]
  intro l
  have h' := tendsto_finsetSum Finset.univ (fun b _ => h (B b) (l.comp (S b)))
  simpa only [LinearMap.comp_apply, ← map_sum, hs] using h'

theorem FrameLimit.eval {u : ℕ → E →ₗ[ℂ] F} {x : E →ₗ[ℂ] F} {v : ℕ → E} {y : E}
    (hu : FrameLimit u x) (hv : FrameLimit v y) :
    FrameLimit (fun n => u n (v n)) (x y) := by
  let B := finBasis ℂ E
  intro l
  have h' := tendsto_finsetSum Finset.univ (fun b _ => (hv (B.coord b)).mul
    (hu (l.comp (LinearMap.applyₗ (B b)))))
  have hs (m : E →ₗ[ℂ] F) (z : E) :
      (∑ b, B.coord b z * l (m (B b))) = l (m z) := by
    simpa only [map_sum, map_smul, smul_eq_mul, Basis.coord_apply] using
      congrArg (fun w => l (m w)) (B.sum_repr z)
  simpa only [LinearMap.comp_apply, LinearMap.applyₗ_apply_apply, hs] using h'

theorem FrameLimit.comp [FiniteDimensional ℂ F] {u : ℕ → F →ₗ[ℂ] G} {x : F →ₗ[ℂ] G}
    {v : ℕ → E →ₗ[ℂ] F} {y : E →ₗ[ℂ] F} (hu : FrameLimit u x) (hv : FrameLimit v y) :
    FrameLimit (fun n => (u n).comp (v n)) (x.comp y) :=
  FrameLimit.pointwise fun z => hu.eval (hv.map (LinearMap.applyₗ z))

/-- Correct a convergent moving basis without changing any limits. -/
theorem FrameLimit.correction (u : ℕ → End ℂ E) (h : FrameLimit u LinearMap.id) :
    ∃ v : ℕ → End ℂ E, FrameLimit v LinearMap.id ∧
      ∀ᶠ n in atTop, (v n).comp (u n) = LinearMap.id := by
  let a := (finBasis ℂ E).equivFun
  let : NormedAddCommGroup E := NormedAddCommGroup.induced E _ a a.injective
  let : NormedSpace ℂ E := NormedSpace.induced ℂ E _ a
  let : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  let e := Module.End.toContinuousLinearMap (𝕜 := ℂ) E
  have he : Tendsto (fun n => e (u n)) atTop (𝓝 1) :=
    (h.map e.toLinearMap).tendsto
  have hi : Tendsto (fun n => Ring.inverse (e (u n))) atTop (𝓝 1) := by
    have h' : ContinuousAt Ring.inverse (1 : E →L[ℂ] E) := NormedRing.inverse_continuousAt 1
    simpa only [Function.comp_def, Ring.inverse_one] using h'.tendsto.comp he
  refine ⟨fun n => e.symm (Ring.inverse (e (u n))), fun l => ?_, ?_⟩
  · exact ((l.comp e.symm.toLinearMap).continuous_of_finiteDimensional.tendsto _).comp hi
  · filter_upwards [he.eventually (Units.nhds (1 : (E →L[ℂ] E)ˣ))] with n hn
    apply e.injective
    change e (e.symm (Ring.inverse (e (u n))) * u n) = e 1
    rw [map_mul, AlgEquiv.apply_symm_apply, map_one, Ring.inverse_mul_cancel _ hn]

end ATG.Cancellation
