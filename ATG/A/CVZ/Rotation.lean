module

public import ATG.A.CVZ.Bounds
public import Mathlib.LinearAlgebra.UnitaryGroup

/-! One-leg unitary changes of coordinates, compactness, and the
action of diagonal scalings on Gram matrices. -/

@[expose] public section
noncomputable section
namespace ATG.A.CVZ
open Finset Real Matrix
open scoped Classical ComplexConjugate

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

def stretch (a : ℝ) (p : I → ℝ) (T : Triple I J K) : Triple I J K :=
  fun i j k => ((p i) ^ (a/2) : ℝ) * T i j k

omit [Fintype J] [Fintype K] in
theorem move_comp (U V : I → I → ℂ) (T : Triple I J K) :
    move U (move V T) = move (compose U V) T := by
  funext i j k
  exact compose_sum V (U i) (fun u => T u j k)

omit [Fintype J] [Fintype K] in
theorem move_identity (T : Triple I J K) : move delta T = T := by
  funext i j k
  simp [move,delta,ite_mul]

omit [Fintype I] in
theorem diag_nonneg (T : Triple I J K) (i : I) : 0 ≤ diag T i :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => Complex.normSq_nonneg _

theorem mass_nonneg (T : Triple I J K) : 0 ≤ mass T :=
  sum_nonneg fun i _ => diag_nonneg T i

omit [Fintype I] in
theorem normSq_le_diag (T : Triple I J K) (i j k) :
    Complex.normSq (T i j k) ≤ diag T i :=
  (single_le_sum (f := fun k => Complex.normSq (T i j k))
    (fun _ _ => Complex.normSq_nonneg _) (mem_univ k)).trans
  (single_le_sum (f := fun j => ∑ k, Complex.normSq (T i j k))
    (fun _ _ => sum_nonneg fun _ _ => Complex.normSq_nonneg _) (mem_univ j))

theorem normSq_le_mass (T : Triple I J K) (i j k) :
    Complex.normSq (T i j k) ≤ mass T :=
  (normSq_le_diag T i j k).trans (single_le_sum (fun i _ => diag_nonneg T i) (mem_univ i))

omit [Fintype I] in
theorem row_vanish {T : Triple I J K} {i} (h : diag T i = 0) (j k) : T i j k = 0 := by
  have he := (normSq_le_diag T i j k).trans h.le
  exact Complex.normSq_eq_zero.mp (le_antisymm he (Complex.normSq_nonneg _))

theorem mass_pos {T : Triple I J K} (h : T ≠ 0) : 0 < mass T := by
  by_contra! hn
  apply h
  funext i j k
  exact Complex.normSq_eq_zero.mp (le_antisymm ((normSq_le_mass T i j k).trans hn)
    (Complex.normSq_nonneg _))

omit [Fintype I] in
theorem rowGram_stretch (a : ℝ) (p : I → ℝ) (T : Triple I J K) (i u : I) :
    rowGram (stretch a p T) i u =
      ((p i ^ (a/2) : ℝ) : ℂ) * (p u ^ (a/2) : ℝ) * rowGram T i u := by
  simp only [rowGram,stretch, map_mul, Complex.conj_ofReal, mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_mul_mul_comm _ _ _ _

omit [Fintype I] in
theorem diag_stretch {a : ℝ} (ha : 0 < a) {p : I → ℝ} (hp : ∀ i, 0 ≤ p i)
    (T : Triple I J K) (i) : diag (stretch a p T) i = p i ^ a * diag T i := by
  have he : p i ^ (a/2) * p i ^ (a/2) = p i ^ a := by
    rw [← rpow_add' (hp _) (by positivity), add_halves]
  apply Complex.ofReal_injective
  rw [diag_eq, rowGram_stretch, ← Complex.ofReal_mul, he, Complex.ofReal_mul, diag_eq]

variable [DecidableEq I]

theorem unitary_columns (U : unitaryGroup I ℂ) : Isometric U := by
  intro i j
  have h := congrArg (fun M : Matrix I I ℂ => M j i) (mem_unitaryGroup_iff'.mp U.property)
  by_cases hij : i = j <;>
    simpa [Matrix.mul_apply, Matrix.one_apply, hij, Ne.symm, mul_comm] using h

theorem unitary_rows (U : unitaryGroup I ℂ) (i j : I) :
    (∑ k, U i k * conj (U j k)) = if i = j then 1 else 0 := by
  have h := congrArg (fun M : Matrix I I ℂ => M i j) (mem_unitaryGroup_iff.mp U.property)
  simpa [Matrix.mul_apply, Matrix.one_apply] using h

theorem unitary_weights (U : unitaryGroup I ℂ) (i) : ∑ j, weights U i j = 1 := by
  apply Complex.ofReal_injective
  simpa [weights, Complex.mul_conj] using unitary_rows U i i

omit [Fintype J] [Fintype K] in
theorem move_mul (U V : unitaryGroup I ℂ) (X : Triple I J K) :
    move U (move V X) = move (U * V : unitaryGroup I ℂ) X := by
  exact move_comp (fun i j => U i j) (fun i j => V i j) X

omit [Fintype J] [Fintype K] in
theorem move_one (X : Triple I J K) : move (1 : unitaryGroup I ℂ) X = X := by
  funext i j k
  simp [move, Matrix.one_apply, ite_mul]

omit [Fintype J] [Fintype K] in
theorem move_inv (U : unitaryGroup I ℂ) (X : Triple I J K) : move U (move (U⁻¹ : unitaryGroup I ℂ) X) = X := by
  rw [move_mul, mul_inv_cancel, move_one]

theorem compact_rotations (I : Type) [Fintype I] [DecidableEq I] :
    IsCompact (unitaryGroup I ℂ : Set (Matrix I I ℂ)) := by
  let D := Set.univ.pi (fun _ : I => Set.univ.pi (fun _ : I => Metric.closedBall (0 : ℂ) 1))
  have HD : IsCompact D := isCompact_univ_pi fun _ =>
    isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have HD' : IsCompact {M : Matrix I I ℂ | M ∈ D} := by
    exact HD
  refine HD'.of_isClosed_subset ?_ ?_
  · have he : (unitaryGroup I ℂ : Set (Matrix I I ℂ)) = {M | M * star M = 1} := by
      ext M
      exact mem_unitaryGroup_iff
    rw [he]
    exact isClosed_eq (by fun_prop) continuous_const
  · intro M hM i _ j _
    rw [Metric.mem_closedBall,dist_zero_right]
    let U : unitaryGroup I ℂ := ⟨M,hM⟩
    have hb : Complex.normSq (M i j) ≤ 1 :=
      (single_le_sum (f := fun k => weights U i k)
        (fun k _ => weights_nonneg _ _ _) (mem_univ j)).trans (unitary_weights U i).le
    rw [Complex.normSq_eq_norm_sq] at hb
    nlinarith [norm_nonneg (M i j)]

local instance rotationCompact (I : Type) [Fintype I] [DecidableEq I] :
    CompactSpace (unitaryGroup I ℂ) := isCompact_iff_compactSpace.mp (compact_rotations I)

end ATG.A.CVZ
