module

public import ATG.B.Chain
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.Fintype.Perm

/-! Bounds at prescribed and unrestricted levels, including unequal label sizes. -/
@[expose] public section
noncomputable section
namespace ATG.B.Chain
open Finset Crown
open scoped Classical

variable {t n k : ℕ} [NeZero n] {S T : Fin n → Finset (Fin t)}

theorem ends (hn : 3 ≤ n) (h : Inc S T) (i : Fin n) : 0 < #(S i) ∧ #(T i) < t := by
  have h₁ : ¬ S i ⊆ S (i+1) := fun he => Cycle.successor_ne hn i (left_le hn h he).symm
  have h₂ : ¬ T (i+1) ⊆ T i := fun he => Cycle.successor_ne hn i (right_le hn h he)
  obtain ⟨x,hx,_⟩ := not_subset.mp h₁
  obtain ⟨y,_,hy⟩ := not_subset.mp h₂
  refine ⟨card_pos.mpr ⟨x,hx⟩,?_⟩
  simpa using card_lt_card (show T i ⊂ univ from ⟨subset_univ _,fun hh => hy (hh (mem_univ _))⟩)

omit [NeZero n] in
theorem disjoint_hits (U : Fin n → Finset (Fin t)) (h : ∀ ⦃i j⦄, U i ⊆ U j → i = j) :
    #(univ.biUnion (hit ∘ U)) = ∑ i, #(hit (U i)) := by
  apply card_biUnion
  intro i _ j _ hn
  apply disjoint_left.mpr
  intro σ h₁ h₂
  exact hn ((nested h₁ h₂).elim (fun he => h he) (fun he => (h he).symm))

theorem joint (hn : 3 ≤ n) (h : Inc S T) :
    (t-1) * ∑ i, (#(hit (S i)) + #(hit (T i))) ≤
      (t+1) * #(univ (α := Equiv.Perm (Fin t))) := by
  let X := univ.biUnion (hit ∘ S)
  let Y := univ.biUnion (hit ∘ T)
  let f := fun i => (hit (S i) ∩ hit (T i)) ∪ (hit (S (i+1)) ∩ hit (T i))
  have hc : X ∩ Y ⊆ univ.biUnion f := by
    intro σ hσ
    obtain ⟨a,b⟩ := mem_inter.mp hσ
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp a
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp b
    have hs := (nested hi hj).resolve_right (reverse_false hn h j i)
    refine mem_biUnion.mpr ⟨j,mem_univ _,?_⟩
    rcases (h i j).mp hs with rfl|rfl
    · exact mem_union_left _ (mem_inter.mpr ⟨hi,hj⟩)
    exact mem_union_right _ (mem_inter.mpr ⟨hi,hj⟩)
  have he : (t+1) * #(X ∩ Y) ≤ 2*(#X+#Y) := by
    calc
      _ ≤ (t+1)*∑ i, #(f i) := Nat.mul_le_mul_left _ ((card_le_card hc).trans card_biUnion_le)
      _ ≤ ∑ i, ((#(hit (S i)) + #(hit (T i))) + (#(hit (S (i+1))) + #(hit (T i)))) := by
        rw [mul_sum]
        apply sum_le_sum
        intro i _
        apply (Nat.mul_le_mul_left _ (card_union_le _ _)).trans
        rw [mul_add]
        exact Nat.add_le_add
          (overlap (ends hn h i).1 (ends hn h i).2
            ⟨(h i i).mpr (.inl rfl),reverse_false hn h i i⟩)
          (overlap (ends hn h (i+1)).1 (ends hn h i).2
            ⟨(h _ i).mpr (.inr rfl),reverse_false hn h i _⟩)
      _ = _ := by
        unfold X Y
        have he : ∑ i, #(hit (S (i+1))) = ∑ i, #(hit (S i)) :=
          Equiv.sum_comp (Equiv.addRight (1 : Fin n)) (fun i => #(hit (S i)))
        simp only [sum_add_distrib,he,disjoint_hits S (fun {_ _} => left_le hn h),disjoint_hits T (fun {_ _} => right_le hn h)]
        omega
  have hu := Nat.mul_le_mul_left (t+1) (card_le_card (subset_univ (X ∪ Y)))
  have hh : ∑ i, (#(hit (S i)) + #(hit (T i))) = #X+#Y := by
    rw [sum_add_distrib,disjoint_hits S (fun {_ _} => left_le hn h),disjoint_hits T (fun {_ _} => right_le hn h)]
  rw [hh]
  have ht := strict_inc hn h 0
  have hb := (ends hn h 0).2
  have hw : (t-1+2)*(#X+#Y) = (t+1)*#(X ∪ Y)+(t+1)*#(X ∩ Y) := by
    rw [show t-1+2=t+1 by omega,← mul_add,card_union_add_card_inter]
  rw [add_mul] at hw
  omega

omit [NeZero n] in
theorem level {a b : ℕ} (hb : b ≤ t) (hab : a < b) :
    t.choose a ≤ t.choose (t/2+1) ∨ t.choose b ≤ t.choose (t/2+1) := by
  have ht : t/2+1 ≤ t := by omega
  rw [← Nat.choose_symm ht]
  by_cases he : t/2 < b
  · right
    rw [← Nat.choose_symm hb]
    exact increasing (by omega) (by omega)
  exact .inl (increasing (by omega) (by omega))

theorem counting (hn : 3 ≤ n) (h : Inc S T) (hk : k < t)
    (he : ∀ i, (t.choose #(S i) ≤ t.choose k ∧ t.choose #(T i) ≤ t.choose (k+1)) ∨
      (t.choose #(T i) ≤ t.choose k ∧ t.choose #(S i) ≤ t.choose (k+1))) :
    (t-1)*n ≤ (t-k)*t.choose k := by
  let N := #(univ (α := Equiv.Perm (Fin t)))
  let M := (t-k)*t.choose k
  have hM : M = (k+1)*t.choose (k+1) := by
    unfold M
    rw [mul_comm,mul_comm (k+1),Nat.choose_succ_right_eq]
  have key (A B : Finset (Fin t)) (ha : t.choose #A ≤ t.choose k) (hb : t.choose #B ≤ t.choose (k+1)) :
      (t+1)*N ≤ M*(#(hit A)+#(hit B)) := by
    rw [mul_add]
    rw [show t+1=t-k+(k+1) by omega,add_mul]
    apply Nat.add_le_add
    · rw [show N = _ from (hit_count A).symm]
      unfold M
      rw [←mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ha)
    rw [hM,show N = _ from (hit_count B).symm,← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hb)
  have hh : n*((t+1)*N) ≤ M*∑ i, (#(hit (S i)) + #(hit (T i))) := by
    rw [mul_sum]
    simpa only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] using
      (sum_le_sum (s:=univ) (f:=fun _ => (t+1)*N)
        (g:=fun i => M*(#(hit (S i))+#(hit (T i)))) (fun i _ => by
          rcases he i with e|e
          · exact key _ _ e.1 e.2
          rw [add_comm #(hit (S i))]
          exact key _ _ e.1 e.2))
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (t+1)*N from
    Nat.mul_pos (by omega) (card_pos.mpr univ_nonempty))
  rw [mul_assoc]
  apply (Nat.mul_le_mul_left _ hh).trans
  rw [mul_left_comm]
  exact Nat.mul_le_mul_left M (joint hn h)

theorem unrestricted (hn : 3 ≤ n) (h : Inc S T) :
    (t-1)*n ≤ (t-t/2)*t.choose (t/2) := by
  have ht := (ends hn h 0).2
  apply counting hn h (by omega)
  intro i
  have hl := strict_inc hn h i
  have hb := (ends hn h i).2
  rcases level hb.le hl with h₁|h₂
  · exact .inr ⟨Nat.choose_le_middle _ _,h₁⟩
  exact .inl ⟨Nat.choose_le_middle _ _,h₂⟩

theorem adjacent (hn : 3 ≤ n) (h : Inc S T) (ha : ∀ i, #(S i) = k) (hb : ∀ i, #(T i) = k+1) :
    (t-1)*n ≤ (t-k)*t.choose k :=
  counting hn h (by have := (ends hn h 0).2; rw [hb] at this; omega)
    (fun i => .inl ⟨by rw [ha],by rw [hb]⟩)

end ATG.B.Chain
