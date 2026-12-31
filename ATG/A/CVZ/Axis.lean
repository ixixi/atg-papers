module

public import ATG.A.CVZ.Balance
public import ATG.A.CVZ.Jacobi

/-! At a minimal factorization the diagonal scaling parameters agree with
the squared lengths of the orthogonal slices. -/

@[expose] public section
noncomputable section
namespace ATG.A.CVZ
open Finset Real Matrix
open scoped ComplexConjugate Classical

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  {a : ℝ} {p : I → ℝ} {T : Triple I J K}

theorem factor_axis (ha : 0 < a) (T : Triple I J K) :
    ∃ S : Triple I J K, stretch a (fun i => root a (diag T i)) S = T ∧
      mass S = ∑ i, root a (diag T i) := by
  let p := fun i => root a (diag T i)
  let S := fun i j k => (((p i)^(a/2) : ℝ) : ℂ)⁻¹ * T i j k
  have hp (i) := root_nonneg a (diag_nonneg T i)
  have hz (i) (h : p i = 0) : diag T i = 0 := by
    rw [← root_pow ha (diag_nonneg T i)]
    exact (congrArg (fun x : ℝ => x^(a+1)) h).trans (zero_rpow (by positivity))
  have he : stretch a p S = T := by
    funext i j k
    rcases (show 0 ≤ p i from hp i).eq_or_lt with h|h
    · simp [stretch,S,row_vanish (hz i h.symm) j k]
    exact mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr (by positivity) : ((p i ^ (a/2) : ℝ) : ℂ) ≠ 0) _
  refine ⟨S, he, sum_congr rfl fun i _ => ?_⟩
  change diag S i = p i
  rcases (show 0 ≤ p i from hp i).eq_or_lt with h|h
  · simp [diag,S,← h,zero_rpow (by positivity : a/2 ≠ 0)]
  apply mul_left_cancel₀ (by positivity : p i ^ a ≠ 0)
  rw [← diag_stretch ha hp, he, show p i ^ a * p i = diag T i from root_pow' ha (diag_nonneg T i)]

variable [DecidableEq I]

def MinimalAxis (a : ℝ) (p : I → ℝ) (T : Triple I J K) : Prop :=
  ∀ (U : unitaryGroup I ℂ) (q : I → ℝ) (S : Triple I J K), Subprob q →
    move U (stretch a p T) = stretch a q S → 1 ≤ mass S

theorem spectral_row {U : unitaryGroup I ℂ} {M : Triple I J K}
    (e : move U M = stretch a p T) (h : Rows M (diag M))
    (ha : 0 < a) (hp : Subprob p) (i) :
    ∑ j, weights U i j * diag M j = p i ^ a * diag T i := by
  change push U (diag M) i = _
  rw [← h.diag U, e, diag_stretch ha hp.pos]

theorem spectral_cross {U : unitaryGroup I ℂ} {M : Triple I J K}
    (e : move U M = stretch a p T) (h : Rows M (diag M))
    (hp : Subprob p) (hd : ∀ i, diag T i = p i)
    (hm : ∀ i j, weights U i j ≠ 0 → diag M j = p i ^ (a+1)) :
    Rows T p := by
  intro i j
  by_cases hij : i = j
  · subst j
    rw [ite_eq_left rfl, ← diag_eq, hd]
  rw [ite_eq_right hij]
  rcases (hp.pos i).eq_or_lt with hi|hi
  · have hz := row_vanish ((hd i).trans hi.symm)
    simp [rowGram,hz]
  rcases (hp.pos j).eq_or_lt with hj|hj
  · have hz := row_vanish ((hd j).trans hj.symm)
    simp [rowGram,hz]
  have h₁ (k : I) : U i k * (conj (U j k) * (diag M k : ℂ)) =
      U i k * conj (U j k) * ((p i ^ (a+1) : ℝ) : ℂ) := by
    by_cases h₁ : U i k = 0
    · simp [h₁]
    rw [hm i k (by simpa [weights,Complex.normSq_eq_zero] using h₁),mul_assoc]
  have hz : rowGram (move U M) i j = 0 := by
    rw [inner_move U]
    simp only [h _ _,mul_ite,mul_zero,Fintype.sum_ite_eq, h₁]
    rw [← sum_mul, unitary_rows, ite_eq_right hij,zero_mul]
  rw [e,rowGram_stretch] at hz
  exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) (Complex.ofReal_ne_zero.mpr (by positivity)))

theorem minimal_axis_state (ha : 0 < a) (hp : Subprob p)
    (ht : mass T = 1) (h : MinimalAxis a p T) : Prob p ∧ Rows T p := by
  obtain ⟨U,hU⟩ := diagonalize (stretch a p T)
  let M := move (U⁻¹ : unitaryGroup I ℂ) (stretch a p T)
  have he : move U M = stretch a p T := move_inv _ _
  let s := fun i => root a (diag M i)
  have hi (i) := row_balance ha (fun j => weights_nonneg U i j) (unitary_weights U i)
    (diag_nonneg M) (hp.pos i) (diag_nonneg T i) (spectral_row he hU ha hp i)
  have hL : ∑ i, (a+1) * (∑ j, weights U i j * s j) = (a+1)*∑ i, s i := by
    rw [← mul_sum, sum_comm]
    simp [← sum_mul, weights_total (unitary_columns U)]
  have hR : ∑ i, (diag T i + a * p i) ≤ (a+1) := by
    rw [sum_add_distrib,← mul_sum,show ∑ i, diag T i = 1 from ht]
    linarith [mul_le_mul_of_nonneg_left hp.total ha.le]
  have hle := sum_le_sum (s := univ) fun i _ => (hi i).1
  have hs : Subprob s := by
    refine ⟨fun i => root_nonneg _ (diag_nonneg M i), ?_⟩
    apply le_of_mul_le_mul_left _ (by positivity : 0 < a+1)
    rw [mul_one, ← hL]
    exact hle.trans hR
  obtain ⟨S,hS,hm⟩ := factor_axis ha M
  have ht' : ∑ i, s i = 1 := le_antisymm hs.total ((h U⁻¹ s S hs hS.symm).trans hm.le)
  rw [ht',mul_one] at hL
  have ho := (sum_eq_sum_iff_of_le (s := univ) (fun i _ => (hi i).1)).mp
    (le_antisymm hle (hR.trans hL.ge))
  have hx (i) := (hi i).2 (ho i (mem_univ i))
  have hd (i) := (hx i).1
  refine ⟨⟨hp.pos, ?_⟩,spectral_cross he hU hp hd (fun i => (hx i).2)⟩
  simpa only [mass,hd] using ht

end ATG.A.CVZ
