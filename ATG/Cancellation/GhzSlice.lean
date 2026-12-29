module

public import ATG.Cancellation.DegLimit
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Algebra.Module.Submodule.Union

/-! The determinant of a contraction under completely mixed label maps. -/

@[expose] public section
noncomputable section
namespace ATG.Cancellation.Slices

open Module Filter
open scoped Topology

variable {I V : Type} [Fintype I] [DecidableEq I] [AddCommGroup V] [Module ℂ V]

def inputMatrix (p : End ℂ (I → ℂ)) : Matrix I I ℂ :=
  Matrix.of (fun i j => p (Pi.single j 1) i)

def contract (Z : (I → ℂ) →ₗ[ℂ] (I → ℂ) →ₗ[ℂ] V) (l : Dual ℂ V) : Matrix I I ℂ :=
  Matrix.of (fun i j => l (Z (Pi.single i 1) (Pi.single j 1)))

theorem contract_labelled (X : I → V) (l : Dual ℂ V) :
    contract (labelled X) l = Matrix.diagonal (fun i => l (X i)) := by
  ext i j
  simp [contract,labelled,labelledOver,Pi.single_apply,Matrix.diagonal_apply,ite_smul]
  by_cases e : i = j
  · simp [e]
  · simp [e, Ne.symm e]

theorem contract_image (X : I → V) (g : Changes (I → ℂ) (I → ℂ) V) (l : Dual ℂ V) :
    contract (imageBy (labelled X) g) l =
      (inputMatrix g.1).transpose * Matrix.diagonal (fun i => l (g.2.2 (X i))) *
        inputMatrix g.2.1 := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [contract,imageBy_apply,Matrix.of_apply,labelled,labelledOver,LinearMap.mk₂_apply,map_sum,
    map_smul,smul_eq_mul,Matrix.mul_diagonal,Matrix.transpose_apply,inputMatrix]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

theorem det_image (X : I → V) (g : Changes (I → ℂ) (I → ℂ) V) (l : Dual ℂ V) :
    (contract (imageBy (labelled X) g) l).det =
      ((inputMatrix g.1).det * (inputMatrix g.2.1).det) * ∏ i, l (g.2.2 (X i)) := by
  rw [contract_image, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal]
  ring

theorem det_limit {X Y : I → V} (h : Degenerates (labelled X) (labelled Y)) :
    ∃ (f : ℕ → End ℂ V) (c : ℕ → ℂ), ∀ l : Dual ℂ V,
      Tendsto (fun n => c n * ∏ i, l (f n (X i))) atTop (𝓝 (∏ i, l (Y i))) := by
  obtain ⟨g,hg⟩ := h
  refine ⟨fun n => (g n).2.2,fun n => (inputMatrix (g n).1).det * (inputMatrix (g n).2.1).det,
    fun l => ?_⟩
  have h' : Tendsto (fun n => contract (imageBy (labelled X) (g n)) l) atTop
      (𝓝 (contract (labelled Y) l)) := by
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
    let t : Dual ℂ ((I → ℂ) →ₗ[ℂ] (I → ℂ) →ₗ[ℂ] V) :=
      { toFun := fun Z => l (Z (Pi.single i 1) (Pi.single j 1))
        map_add' := by intros; simp
        map_smul' := by intros; simp }
    exact hg t
  have hc : Continuous (fun M : Matrix I I ℂ => M.det) := continuous_id.matrix_det
  simpa only [Function.comp_def,det_image,contract_labelled,Matrix.det_diagonal] using
    (hc.tendsto _).comp h'

end ATG.Cancellation.Slices
