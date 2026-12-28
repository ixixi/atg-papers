module

public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! Sign control along a rational pencil, with one interval for all column choices. -/

@[expose] public section

open Filter
open scoped Topology
noncomputable section

namespace ATG.A

variable {r m : ℕ}

/-- The order of the selected columns matters. -/
def minor {K : Type*} [CommRing K] (Z : Matrix (Fin r) (Fin m) K)
    (e : Fin r ↪ Fin m) : K :=
  (Z.submatrix id e).det

/-- A condition on maximal minors. Applications have `r ≤ m`. -/
def Uniform {K : Type*} [CommRing K] (Z : Matrix (Fin r) (Fin m) K) : Prop :=
  ∀ e : Fin r ↪ Fin m, minor Z e ≠ 0

def SameSigns (A B : Matrix (Fin r) (Fin m) ℝ) : Prop :=
  ∀ e : Fin r ↪ Fin m, 0 < minor A e * minor B e

theorem SameSigns.uniform {A B : Matrix (Fin r) (Fin m) ℝ}
    (h : SameSigns A B) : Uniform B := by
  intro e he
  simpa [he] using h e

/-- Extension of scalars out of the rationals. -/
def extend (K : Type*) [Field K] [CharZero K] (A : Matrix (Fin r) (Fin m) ℚ) :
    Matrix (Fin r) (Fin m) K := A.map (Rat.castHom K)

theorem minor_extend (K : Type*) [Field K] [CharZero K]
    (A : Matrix (Fin r) (Fin m) ℚ) (e : Fin r ↪ Fin m) :
    minor (extend K A) e = (Rat.castHom K) (minor A e) :=
  ((Rat.castHom K).map_det (A.submatrix id e)).symm

theorem uniform_extend_iff (K : Type*) [Field K] [CharZero K]
    (A : Matrix (Fin r) (Fin m) ℚ) : Uniform (extend K A) ↔ Uniform A := by
  simp [Uniform, minor_extend]

theorem extend_pencil (K : Type*) [Field K] [CharZero K]
    (A V : Matrix (Fin r) (Fin m) ℚ) (t : ℚ) :
    extend K (A + t • V) = extend K A + (t : K) • extend K V := by
  ext i j
  simp [extend]

theorem continuous_minor_pencil (A V : Matrix (Fin r) (Fin m) ℝ)
    (e : Fin r ↪ Fin m) : Continuous (fun t : ℝ => minor (A + t • V) e) := by
  have hc : Continuous (fun t : ℝ => A + t • V) :=
    continuous_const.add (continuous_id.smul continuous_const)
  exact (hc.matrix_submatrix id e).matrix_det

theorem sign_interval {A : Matrix (Fin r) (Fin m) ℝ} (hA : Uniform A)
    (V : Matrix (Fin r) (Fin m) ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u : ℝ, |u| < δ → SameSigns A (A + u • V) := by
  have h : ∀ᶠ u : ℝ in 𝓝 0, SameSigns A (A + u • V) := by
    unfold SameSigns
    refine eventually_all.mpr fun e => ?_
    have hp : 0 < minor A e * minor (A + (0 : ℝ) • V) e := by
      simpa using mul_self_pos.mpr (hA e)
    exact (continuous_const.mul (continuous_minor_pencil A V e)).continuousAt.eventually
      (lt_mem_nhds hp)
  simpa [Metric.eventually_nhds_iff, Real.dist_eq] using h

/-- Any norm can be used for size control. Only positive homogeneity along the
chosen ray is needed. -/
theorem small_segment {A : Matrix (Fin r) (Fin m) ℚ} (hA : Uniform A)
    (V : Matrix (Fin r) (Fin m) ℚ) (N : Matrix (Fin r) (Fin m) ℝ → ℝ)
    (hN : ∀ (u : ℝ), 0 ≤ u → N (u • extend ℝ V) = u * N (extend ℝ V))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧ ∀ u : ℝ, 0 ≤ u → u < δ →
      SameSigns (extend ℝ A) (extend ℝ A + u • extend ℝ V) ∧
      N ((extend ℝ A + u • extend ℝ V) - extend ℝ A) < ε := by
  obtain ⟨d, hd, hs⟩ := sign_interval ((uniform_extend_iff ℝ A).mpr hA) (extend ℝ V)
  have h : ∀ᶠ u : ℝ in 𝓝 0, u * N (extend ℝ V) < ε :=
    (continuous_id.mul continuous_const).continuousAt.eventually
      (gt_mem_nhds (by simpa using hε : (0 : ℝ) * N (extend ℝ V) < ε))
  obtain ⟨b, hb, hn⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨min ε (min d b), lt_min hε (lt_min hd hb), min_le_left _ _, ?_⟩
  intro u hu hu'
  obtain ⟨hu₁, hu₂⟩ := lt_min_iff.mp (lt_min_iff.mp hu').2
  refine ⟨hs u (by rwa [abs_of_nonneg hu]), ?_⟩
  rw [add_sub_cancel_left, hN u hu]
  exact hn (by rwa [Real.dist_eq, sub_zero, abs_of_nonneg hu])

end ATG.A
