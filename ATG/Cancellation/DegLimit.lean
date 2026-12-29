module

public import ATG.Cancellation.DegStabilizer
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Sequences

/-! A single sequence of local images, tested by every coordinate functional. -/

@[expose] public section
noncomputable section
namespace ATG.Cancellation

open Filter Module
open scoped Topology

variable {A B C : Type}
  [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
  [AddCommGroup C] [Module ℂ C]

/-- An arbitrary one-term local image, allowing singular changes. -/
def imageBy (R : A →ₗ[ℂ] B →ₗ[ℂ] C) (g : Changes A B C) : A →ₗ[ℂ] B →ₗ[ℂ] C :=
  ((R.comp g.1).compl₂ g.2.1).compr₂ g.2.2

@[simp] theorem imageBy_apply (R : A →ₗ[ℂ] B →ₗ[ℂ] C) (g : Changes A B C) (a : A) (b : B) :
    imageBy R g a b = g.2.2 (R (g.1 a) (g.2.1 b)) := rfl

/-- All linear tests of the tensor must converge on the same sequence of changes. -/
def Degenerates (R S : A →ₗ[ℂ] B →ₗ[ℂ] C) : Prop :=
  ∃ g : ℕ → Changes A B C, ∀ l : Dual ℂ (A →ₗ[ℂ] B →ₗ[ℂ] C),
    Tendsto (fun n => l (imageBy R (g n))) atTop (𝓝 (l S))

variable {R S : A →ₗ[ℂ] B →ₗ[ℂ] C}

theorem LocalEquiv.degenerates (h : LocalEquiv R S) : Degenerates R S := by
  obtain ⟨α, β, γ, he⟩ := h
  let g : Changes A B C := (α.symm.toLinearMap, β.symm.toLinearMap, γ.toLinearMap)
  have hg : imageBy R g = S := by
    ext a b
    change γ (R (α.symm a) (β.symm b)) = S a b
    rw [he, α.apply_symm_apply, β.apply_symm_apply]
  refine ⟨fun _ => g, fun l => ?_⟩
  simp only [hg]
  exact tendsto_const_nhds

variable {T : Type} [NormedAddCommGroup T] [NormedSpace ℂ T] [FiniteDimensional ℂ T]

/-- Scalar tests give convergence in every finite-dimensional complex normed model. -/
theorem Degenerates.mem_closure (h : Degenerates R S) (e : (A →ₗ[ℂ] B →ₗ[ℂ] C) ≃ₗ[ℂ] T) :
    e S ∈ closure (Set.range (fun g => e (imageBy R g))) := by
  obtain ⟨g, hg⟩ := h
  refine mem_closure_iff_seq_limit.mpr
    ⟨fun n => e (imageBy R (g n)), fun n => ⟨g n, rfl⟩, ?_⟩
  let d := (Module.finBasis ℂ T).equivFun
  have ht : Tendsto (fun n => d (e (imageBy R (g n)))) atTop (𝓝 (d (e S))) := by
    apply tendsto_pi_nhds.mpr
    intro i
    exact hg ((LinearMap.proj i).comp (d.toLinearMap.comp e.toLinearMap))
  have hc : Continuous d.symm := d.symm.toLinearMap.continuous_of_finiteDimensional
  simpa only [Function.comp_def, LinearEquiv.symm_apply_apply] using
    (hc.tendsto (d (e S))).comp ht

theorem degenerates_iff_mem_closure (e : (A →ₗ[ℂ] B →ₗ[ℂ] C) ≃ₗ[ℂ] T) :
    Degenerates R S ↔ e S ∈ closure (Set.range (fun g => e (imageBy R g))) := by
  refine ⟨fun h => h.mem_closure e, ?_⟩
  intro h
  obtain ⟨x, hx, ht⟩ := mem_closure_iff_seq_limit.mp h
  choose g hg using hx
  refine ⟨g, fun l => ?_⟩
  have hc : Continuous (fun y => l (e.symm y)) :=
    (l.comp e.symm.toLinearMap).continuous_of_finiteDimensional
  have hlim := (hc.tendsto (e S)).comp ht
  change ∀ n, e (imageBy R (g n)) = x n at hg
  simpa only [Function.comp_def, ← hg, LinearEquiv.symm_apply_apply] using hlim

end ATG.Cancellation
