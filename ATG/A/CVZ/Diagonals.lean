module

public import ATG.A.CVZ.Triangular

/-! Taking the diagonal in any orthonormal frame increases entropy. -/

@[expose] public section
noncomputable section
namespace ATG.A.CVZ
open Finset Real
open scoped Classical ComplexConjugate

variable {I J K A B C : Type} [Fintype I] [Fintype J] [Fintype K]
  [Fintype A] [Fintype B] [Fintype C]

def push (U : A → I → ℂ) (p : I → ℝ) (a : A) := ∑ i, weights U a i * p i

theorem Prob.push {p : I → ℝ} {U : A → I → ℂ} (h : Prob p) (hu : Isometric U) :
    Prob (CVZ.push U p) := by
  refine ⟨fun a => sum_nonneg fun i _ => mul_nonneg (weights_nonneg _ _ _) (h.pos i), ?_⟩
  unfold CVZ.push
  rw [sum_comm]
  simp [← sum_mul, weights_total hu, h.total]

theorem push_entropy {p : I → ℝ} {U : A → I → ℂ} (h : Prob p) (hu : Isometric U)
    (hrow : ∀ a, ∑ i, weights U a i ≤ 1) : entropyNat p ≤ entropyNat (push U p) := by
  have hp := h.push hu
  have hl (a : A) : push U p a * log (push U p a) ≤
      ∑ i, weights U a i * (p i * log (p i)) := by
    have hi (i) : weights U a i * p i * log (push U p a) -
        weights U a i * (p i * log (p i)) ≤
        weights U a i * push U p a - weights U a i * p i := by
      rcases (weights_nonneg U a i).eq_or_lt with hz|hh
      · simp [← hz]
      have he := gibbs_term (h.pos i) (hp.pos a) zero_lt_one (by
        intro ht
        exact (mul_pos hh ht).trans_le
          (single_le_sum (f := fun i => weights U a i * p i)
            (fun j _ => mul_nonneg (weights_nonneg _ _ _) (h.pos j)) (mem_univ i)))
      rw [Real.log_one, mul_zero, zero_add, div_one] at he
      rw [mul_assoc, ← mul_sub, ← mul_sub (weights U a i)]
      exact mul_le_mul_of_nonneg_left he hh.le
    have he := sum_le_sum (s := univ) fun i _ => hi i
    rw [sum_sub_distrib, sum_sub_distrib, ← sum_mul, ← sum_mul] at he
    have hb := mul_le_mul_of_nonneg_right (hrow a) (hp.pos a)
    unfold push at *
    linarith
  have hm := sum_le_sum (s := univ) fun a _ => hl a
  rw [sum_comm (f := fun a i => weights U a i * (p i * log (p i)))] at hm
  simp only [← sum_mul, weights_total hu, one_mul] at hm
  exact neg_le_neg hm

def move (U : A → I → ℂ) (X : Triple I J K) : Triple A J K :=
  fun a j k => ∑ i, U a i * X i j k

def diag (X : Triple I J K) (i : I) : ℝ := ∑ j, ∑ k, Complex.normSq (X i j k)

omit [Fintype I] in
theorem diag_eq (X : Triple I J K) (i : I) : (diag X i : ℂ) = rowGram X i i := by
  simp [diag, rowGram, Complex.mul_conj]

omit [Fintype A] in
theorem inner_move (U : A → I → ℂ) (X : Triple I J K) (a b : A) :
    rowGram (move U X) a b =
      ∑ i, U a i * ∑ u, conj (U b u) * rowGram X i u := by
  simp only [move, rowGram, map_sum, map_mul, mul_sum, sum_mul]
  conv_rhs => rw [sum_comm]
  conv_lhs => arg 2; ext j; rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  conv_lhs => arg 2; ext j; rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  ring

omit [Fintype A] in
theorem Rows.diag {X : Triple I J K} {p : I → ℝ} (h : Rows X p) (U : A → I → ℂ) :
    CVZ.diag (move U X) = push U p := by
  funext a
  apply Complex.ofReal_injective
  rw [diag_eq, inner_move]
  simp [h _ _, push, weights, Complex.mul_conj, mul_ite, ← mul_assoc]

theorem Isometric.dot {U : A → I → ℂ} (hu : Isometric U) (x y : I → ℂ) :
    (∑ a, (∑ i, U a i * x i) * conj (∑ i, U a i * y i)) = ∑ i, x i * conj (y i) := by
  calc
    _ = ∑ i, ∑ j, (∑ a, U a i * conj (U a j)) * (x i * conj (y j)) := by
      simp only [map_sum, map_mul, mul_sum, sum_mul]
      conv_rhs => rw [sum_comm]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun j _ => sum_congr rfl fun a _ => mul_mul_mul_comm _ _ _ _
    _ = _ := by simp [hu _ _, ite_mul]

omit [Fintype J] in
theorem preserve_second {U : A → I → ℂ} (hu : Isometric U) (X : Triple I J K) :
    rowGram (cycle (move U X)) = rowGram (cycle X) := by
  funext j l
  simp only [rowGram,cycle,move]
  exact sum_congr rfl fun k _ => hu.dot (fun i => X i j k) (fun i => X i l k)

omit [Fintype K] in
theorem preserve_third {U : A → I → ℂ} (hu : Isometric U) (X : Triple I J K) :
    rowGram (cycle (cycle (move U X))) = rowGram (cycle (cycle X)) := by
  funext k l
  simp only [rowGram,cycle,move]
  rw [sum_comm, sum_comm (s := univ (α := I))]
  exact sum_congr rfl fun j _ => hu.dot (fun i => X i j k) (fun i => X i j l)

omit [Fintype A] [Fintype B] [Fintype C] in
theorem local_cycle (a : A → I → ℂ) (b : B → J → ℂ) (c : C → K → ℂ) (X : Triple I J K) :
    cycle (localImage a b c X) = localImage b c a (cycle X) := by
  funext i j k
  simp only [cycle, localImage]
  rw [interchange (a k) (b i)]
  simp_rw [interchange (a k) (c j)]

omit [Fintype A] in
theorem diag_local {X : Triple I J K} {p : I → ℝ} (h : Rows X p)
    (a : A → I → ℂ) {b : B → J → ℂ} {c : C → K → ℂ}
    (hb : Isometric b) (hc : Isometric c) :
    diag (localImage a b c X) = push a p := by
  let X' := cycle (move c (cycle (cycle X)))
  let X'' := cycle (cycle (move b (cycle X')))
  have he : Rows X' p := by
    intro i j
    unfold X'
    rw [preserve_second hc]
    exact h i j
  have hf : Rows X'' p := by
    intro i j
    unfold X''
    rw [preserve_third hb]
    exact he i j
  exact hf.diag a

end ATG.A.CVZ
