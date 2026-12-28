module

public import ATG.B.ObserversMix
import Mathlib.Tactic.Linarith

/-! Arbitrary finite branching at each split. -/

@[expose] public section
noncomputable section

namespace ATG.B.Observers

open ATG.Types Finset

variable {H E B : Type*} [Fintype H] [Fintype E] {I : H → Type*}
  {L : (i : H) → E → I i} {q : E → ℝ}

omit [Fintype E] in
/-- Grouping children preserves pairwise compatibility with the remaining child. -/
theorem group_compatible {U : Type*} {f : E → U} {p : B → E → ℝ}
    (hc : ∀ j k, SameConditional f (p j) (p k)) (j : B) (w : B → ℝ) (S : Finset B) :
    SameConditional f (p j) (fun e => ∑ k ∈ S, w k * p k e) := by
  intro e d hed
  rw [mul_sum,mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_left_comm, hc j k e d hed,mul_left_comm]

/-- Peel off one branch and renormalize the rest, if their mass is positive. -/
theorem finite_mix (hq : q ∈ laws E) (i : H) {p : B → E → ℝ} {s w : B → ℝ}
    (hc : ∀ j k, SameConditional (L i) (p j) (p k))
    (hp : ∀ j, p j ∈ laws E) (hf : ∀ j, s j ∈ feasible L q (p j))
    (S : Finset B) (hw : ∀ j, 0 ≤ w j) (h1 : ∑ j ∈ S, w j = 1) :
    (∑ j ∈ S, w j * s j) ∈ feasible L q (fun e => ∑ j ∈ S, w j * p j e) := by
  classical
  induction S using Finset.induction_on generalizing w with
  | empty => simp at h1
  | @insert j S hj ih =>
    rw [sum_insert hj] at h1
    let m := ∑ k ∈ S, w k
    have hm : 0 ≤ m := sum_nonneg fun k _ => hw k
    have hsum : w j + m = 1 := h1
    simp only [sum_insert hj]
    rcases hm.eq_or_lt with hz|hm
    · have he (k) (hk : k ∈ S) : w k = 0 :=
        le_antisymm ((single_le_sum (fun k _ => hw k) hk).trans_eq hz.symm) (hw k)
      have hn (z : B → ℝ) : (∑ k ∈ S, w k * z k) = 0 :=
        sum_eq_zero fun k hk => by rw [he k hk,zero_mul]
      have hj1 : w j = 1 := by linarith
      simp only [hn s,show ∀ e, (∑ k ∈ S, w k * p k e) = 0 from fun e => hn (fun k => p k e),
        hj1,one_mul,add_zero]
      exact hf j
    let u := fun k => w k / m
    have hu (k) : 0 ≤ u k := div_nonneg (hw k) hm.le
    have hnorm : ∑ k ∈ S, u k = 1 := by
      simp only [u,div_eq_mul_inv,← sum_mul]
      exact mul_inv_cancel₀ hm.ne'
    have hr (e) : 0 ≤ ∑ k ∈ S, u k * p k e :=
      sum_nonneg fun k _ => mul_nonneg (hu k) ((hp k).1 e)
    have hmix := feasible_mix (hp j).1 hr hq.1 i (group_compatible hc j u S)
      (hf j) (ih hu hnorm) (show w j ∈ Set.Icc (0:ℝ) 1 from ⟨hw j,by linarith⟩)
    have he (z : B → ℝ) : (1-w j)*(∑ k ∈ S, u k * z k) = ∑ k ∈ S, w k * z k := by
      rw [show 1-w j = m by linarith,mul_sum]
      exact sum_congr rfl fun k _ => by unfold u; rw [← mul_assoc,mul_div_cancel₀ _ hm.ne']
    simp only [he s,show ∀ e, (1-w j)*(∑ k ∈ S, u k * p k e) = ∑ k ∈ S, w k * p k e
      from fun e => he (fun k => p k e)] at hmix
    exact hmix

/-- A finite tree in which each internal node chooses its own arity. -/
inductive FiniteTree (L : (i : H) → E → I i) (q : E → ℝ) : (E → ℝ) → ℝ → Prop where
  | leaf {p : E → ℝ} {s : ℝ} : s ∈ feasible L q p → FiniteTree L q p s
  | split {n : ℕ} {p : Fin n → E → ℝ} {s w : Fin n → ℝ} (i : H)
      (hp : ∀ j, p j ∈ laws E) (hw : w ∈ laws (Fin n))
      (hc : ∀ j k, SameConditional (L i) (p j) (p k))
      (children : ∀ j, FiniteTree L q (p j) (s j)) :
      FiniteTree L q (fun e => ∑ j, w j * p j e) (∑ j, w j * s j)

theorem finite_tree_iff {p : E → ℝ} {s : ℝ} (hq : q ∈ laws E) :
    FiniteTree L q p s ↔ s ∈ feasible L q p := by
  refine ⟨fun h => ?_,FiniteTree.leaf⟩
  induction h with
  | leaf h => exact h
  | split i hp hw hc _ ih => exact finite_mix hq i hc hp ih univ hw.1 hw.2

end ATG.B.Observers
