module

public import ATG.B.Visits
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Tactic.FieldSimp

/-! A two-coordinate potential instead of a product of one-level efficiency bounds. -/
@[expose] public section
noncomputable section
namespace ATG.B.Dense

open Finset
open scoped Classical
variable {B : F} {d k t b L : ℕ}

theorem vandermonde (t : ℕ) (h : #B ≤ k) :
    (∑ A ∈ B.powerset, (t.choose (k-#A) : ℝ)) = (t+#B).choose k := by
  induction B using Finset.induction_on generalizing k with
  | empty => simp
  | @insert a B ha ih =>
    rw [card_insert_of_notMem ha] at h
    rw [sum_powerset_insert ha,ih (by omega),card_insert_of_notMem ha,← Nat.add_assoc,
      Nat.choose_succ_left _ _ (by omega)]
    push_cast
    have e := ih (k := k-1) (by omega)
    rw [← e]
    have q : (∑ A ∈ B.powerset, (t.choose (k-#(insert a A)) : ℝ)) =
        ∑ A ∈ B.powerset, (t.choose (k-1-#A) : ℝ) := by
      apply sum_congr rfl
      intro A hA
      rw [card_insert_of_notMem (notMem_mono (mem_powerset.mp hA) ha),
        show k-(#A+1)=k-1-#A by omega]
    rw [q]
    ring

theorem layer (B : F) (q : ℕ) (f : ℕ → ℝ) :
    (∑ A ∈ B.powersetCard q, f #A) = B.card.choose q * f q := by
  rw [sum_congr rfl (g := fun _ => f q)
    (fun A hA => congrArg f (mem_powersetCard.mp hA).2),sum_const,card_powersetCard,nsmul_eq_mul]

theorem bad_weight (B : F) (f : ℕ → ℝ) :
    (∑ A ∈ B.powerset, f #A) =
    (∑ A ∈ options B, f #A) + (f 0 + #B * f 1) := by
  let bad := B.powerset.filter fun A => ¬ 2 ≤ #A
  have e : bad = B.powersetCard 0 ∪ B.powersetCard 1 := by
    ext A
    simp only [bad,mem_filter,mem_powerset,mem_union,mem_powersetCard]
    by_cases ha : A ⊆ B <;> simp only [ha,true_and,false_and] <;> first | omega | simp
  have dis : Disjoint (B.powersetCard 0) (B.powersetCard 1) := by
    rw [disjoint_left]
    intro A h g
    have := (mem_powersetCard.mp h).2
    have := (mem_powersetCard.mp g).2
    omega
  have h := sum_filter_add_sum_filter_not B.powerset (fun A => 2 ≤ #A) (fun A => f #A)
  unfold bad at e
  rw [e,sum_union dis,layer,layer] at h
  simpa [options] using h.symm

theorem down (h : b ≤ k) (hb : 0 < b) (ht : t ≤ 2*L*b) :
    t.choose k ≤ (2*L)*t.choose (k-1) := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < k by omega)
  have e := Nat.choose_succ_right_eq t (k-1)
  rw [Nat.sub_add_cancel (show 1 ≤ k by omega)] at e
  rw [e,mul_comm (2*L),mul_assoc]
  exact Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans
    (ht.trans (Nat.mul_le_mul_left _ h)))

theorem low_mass (hl : 1 ≤ L) (hb : 2 ≤ #B) (ht : t ≤ 2*L*#B) (hk : 2*#B ≤ k) :
    (#B:ℝ) * (t.choose k + (#B:ℝ)*t.choose (k-1)) ≤
      24*(L:ℝ)^2*((t+#B).choose k:ℝ) := by
  have h := down (show #B ≤ k by omega) (by omega) ht
  have h' := down (show #B ≤ k-1 by omega) (by omega) ht
  rw [show k-1-1=k-2 by omega] at h'
  have ha : (#B:ℝ)^2 ≤ 4*((#B).choose 2:ℝ) := by
    have he := Nat.two_mul_choose_two #B
    exact_mod_cast (show #B^2 ≤ 4*(#B).choose 2 by
      nlinarith [Nat.sub_add_cancel (show 1 ≤ #B by omega),Nat.mul_sub_left_distrib #B #B 1])
  have hu : ((#B).choose 2:ℝ) * t.choose (k-2) ≤ (t+#B).choose k := by
    rw [← vandermonde (B:=B) t (by omega)]
    have hh := layer B 2 (fun j => (t.choose (k-j) : ℝ))
    rw [← hh]
    exact sum_le_sum_of_subset_of_nonneg
      (fun A hA => mem_powerset.mpr (mem_powersetCard.mp hA).1) (by intros; positivity)
  have e : (t.choose (k-1):ℝ) ≤ (2*L:ℝ)*t.choose (k-2) := by exact_mod_cast h'
  have f : (t.choose k:ℝ) ≤ (2*L:ℝ)*((2*L:ℝ)*t.choose (k-2)) :=
    le_trans (by exact_mod_cast h) (mul_le_mul_of_nonneg_left e (by positivity))
  have h1 : (1:ℝ) ≤ L := by exact_mod_cast hl
  have h2 : (1:ℝ) ≤ #B := by exact_mod_cast (show 1 ≤ #B by omega)
  calc
    _ ≤ (#B:ℝ) * ((2*L:ℝ)*((2*L:ℝ)*t.choose (k-2)) +
        (#B:ℝ)*((2*L:ℝ)*t.choose (k-2))) := by gcongr
    _ ≤ 6*(L:ℝ)^2 * (#B:ℝ)^2 * t.choose (k-2) := by
      have eq : 4*(L:ℝ)^2*(#B:ℝ) + 2*(L:ℝ)* (#B:ℝ)^2 ≤ 6*(L:ℝ)^2 * (#B:ℝ)^2 := by
        nlinarith [mul_nonneg (show 0 ≤ (L:ℝ)^2 by positivity)
            (show 0 ≤ (#B:ℝ)^2 - (#B:ℝ) by nlinarith),
          mul_nonneg (show 0 ≤ (L:ℝ)^2 - L by nlinarith) (show 0 ≤ (#B:ℝ)^2 by positivity)]
      convert mul_le_mul_of_nonneg_right eq (Nat.cast_nonneg (α:=ℝ) (t.choose (k-2))) using 1
      ring
    _ ≤ 6*(L:ℝ)^2 * (4*((#B).choose 2:ℝ)) * t.choose (k-2) := by gcongr
    _ = 24*(L:ℝ)^2 * (((#B).choose 2:ℝ)*t.choose (k-2)) := by ring
    _ ≤ _ := by gcongr

end ATG.B.Dense
