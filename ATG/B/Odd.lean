module

public import ATG.B.Disjointness
import Mathlib.Algebra.Group.Fin.Basic

/-! Induced even cycles in odd graphs. -/
@[expose] public section
noncomputable section
namespace ATG.B.Dense

open Finset Nat Crown
open scoped Classical

theorem longest (s : ℕ) : IsGreatest {n | Long s n} (w s) := by
  have h : Long s 0 := by
    refine ⟨fun _ => ∅,fun _ => ∅,?_,?_,?_,?_,?_⟩
    all_goals intro i; exact Fin.elim0 i
  have hb : BddAbove {n | Long s n} := ⟨centralBinom s,fun _ h => long_le h⟩
  exact ⟨Nat.sSup_mem ⟨0,h⟩ hb,fun _ h => (max_length h).1⟩

def OddCycle (r n : ℕ) [NeZero n] : Prop :=
  ∃ A B : Fin n → Finset (Fin (2*r+1)), Function.Injective A ∧ Function.Injective B ∧
    (∀ i, #(A i) = r) ∧ (∀ j, #(B j) = r) ∧
    (∀ i j, A i ≠ B j ∧ ¬ Disjoint (A i) (A j) ∧ ¬ Disjoint (B i) (B j)) ∧
    (∀ i j, Disjoint (A i) (B j) ↔ i=j ∨ i=j+1)

theorem odd_of_middle {s n : ℕ} [NeZero n] (hs : 1 ≤ s) (hn : 3 ≤ n)
    (h : Design n (2*s) s (2*s-s-1)) : OddCycle (s+1) n := by
  obtain ⟨S,T,h,ha,hb⟩ := h
  let f := (Fintype.equivFinOfCardEq (α:=Fin (2*s) ⊕ Fin 3)
    (by simp; omega : Fintype.card (Fin (2*s) ⊕ Fin 3) = 2*(s+1)+1)).toEmbedding
  let a (i) := (S i).disjSum ({0} : Finset (Fin 3))
  let b (i) := (T i)ᶜ.disjSum ({1,2} : Finset (Fin 3))
  refine ⟨fun i => (a i).map f,fun j => (b j).map f,?_,?_,?_,?_,?_,?_⟩
  · intro i j e
    simp only [map_inj, a,disjSum_inj] at e
    exact left_le hn h e.1.subset
  · intro i j e
    simp only [map_inj, b,disjSum_inj] at e
    exact right_le hn h (compl_injective e.1).subset
  · intro i
    unfold a
    rw [card_map,card_disjSum,ha,card_singleton]
  · intro i
    unfold b
    rw [card_map,card_disjSum,card_compl,Fintype.card_fin,hb,card_pair (by decide)]
    omega
  · intro i j
    simp only [Finset.disjoint_map, a,b]
    refine ⟨fun e => ?_,?_,?_⟩
    · have e' := (disjSum_inj.mp (Finset.map_injective _ e)).2
      revert e'
      decide
    · exact fun hd => (Finset.disjoint_left.mp hd) (a:=Sum.inr (0 : Fin 3)) (by simp) (by simp)
    · exact fun hd => (Finset.disjoint_left.mp hd) (a:=Sum.inr (1 : Fin 3)) (by simp) (by simp)
  · intro i j
    rw [disjoint_map,← h,disjoint_left,subset_iff]
    constructor
    · intro h' x hx
      by_contra hx'
      exact h' (a:=.inl x) (by simp [a,hx]) (by simp [b,hx'])
    · rintro h' (x|x) hx hy
      · simp [a,b] at hx hy
        exact hy (h' hx)
      · simp [a,b] at hx hy
        subst x
        revert hy
        decide

theorem odd_size (s : ℕ) :
    (2*(s+1)+1).choose (s+1) ≤ 8*centralBinom s := by
  have h (k) : (2*(s+1)).choose k ≤ 4*centralBinom s :=
    (choose_le_centralBinom k (s+1)).trans (by
      apply Nat.le_of_mul_le_mul_left _ (show 0 < s+1 by omega)
      rw [succ_mul_centralBinom_succ]
      nlinarith)
  rw [choose_succ_succ']
  have := h s
  have := h (s+1)
  omega

theorem odd_cycles : ∃ c : ℝ, 0 < c ∧ ∃ D : ℕ, ∀ r : ℕ, D ≤ r →
    ∀ (n : ℕ) [NeZero n], 3 ≤ n → (2*n:ℝ) ≤ c*(2*r+1).choose r → OddCycle r n := by
  obtain ⟨c,hc,D,h⟩ := middle
  refine ⟨c/4,by positivity,D+2,?_⟩
  rintro (_|r) hr n _ hn h'
  · omega
  apply odd_of_middle (by omega) hn (h r (by omega) n hn _)
  have hu : ((2*(r+1)+1).choose (r+1):ℝ) ≤ 8*centralBinom r := by exact_mod_cast odd_size r
  nlinarith

end ATG.B.Dense
