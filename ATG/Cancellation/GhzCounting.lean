module

public import ATG.Cancellation.GhzPacking

/-! The two counts for a prescribed divisor and the table for two copies. -/

@[expose] public section
namespace ATG.Cancellation.GHZ

open Finset

variable {m q : ℕ}

theorem part_short (hm : 2 ≤ m) (i : BlockIdx m) : parts m i 2 < m + 1 := by
  unfold parts
  split_ifs <;> omega

theorem dimension_arithmetic (hm : 2 ≤ m) : 8 * m^2 - 2 - 2 * (2 * m - 1) = 8 * m^2 - 4 * m := by
  omega

theorem tent_edges (hm : 2 ≤ m) : tent m 1 = 1 ∧ tent m (2 * m - 1) = 1 := by
  unfold tent
  omega

theorem unequal_change (hm : 2 ≤ m) (i : BlockIdx m) :
    (∑ b, weightTest m (splitLengths i 0 b)) - (∑ b, weightTest m (splitLengths i 1 b)) =
      if i.val + 1 = m then -2 * (m : ℤ) else 0 := by
  have h₀ := weight_discrepancy hm i 0 (Or.inl rfl)
  have h₁ := weight_discrepancy hm i 1 (Or.inr rfl)
  unfold discrepancy at h₀ h₁
  by_cases h : i.val + 1 = m <;> simp [h] at h₀ h₁ ⊢ <;> linarith

theorem target_change (hm : 2 ≤ m) (q : ℕ) :
    (∑ i : BlockIdx m, ∑ _ : Fin q, discrepancy (weightTest m) i 1) = -2 * (q : ℤ) := by
  simp only [weight_discrepancy hm _ 1 (Or.inr rfl), one_ne_zero, and_false, ite_false,
    mul_zero, add_zero, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_sum, sum_middle hm, mul_comm]

theorem prescribed_count (hm : 2 ≤ m) (r : ℕ) (f : ℕ → ℤ) :
    let D := fun i : BlockIdx m => secondDiff (shifted m f) i.val
    let H := endpointDiff m (shifted m f)
    let total :=
      (∑ k : Fin (m * r) × CircuitIdx m, f (lengths m k.2)) -
      ∑ u : (Fin (m * r) × BlockIdx m) × Bool,
        f (splitLengths u.1.2 (schedule m r u.1) u.2)
    let raw := (m : ℤ) * r * (∑ i, D i) -
      r * (∑ i : BlockIdx m with i.val + 1 ≠ m, ((m : ℤ) - tent m (i.val + 1)) * D i) - r * H
    let weighted := (r : ℤ) * ((∑ i, (tent m (i.val + 1) : ℤ) * D i) - H)
    total = raw ∧ raw = weighted ∧ weighted = 0 := by
  intro D H total raw weighted
  have hw : weighted = 0 := by
    unfold weighted H D
    rw [weighted_second hm, sub_self, mul_zero]
  have he : raw = weighted := by
    have h : (∑ i : BlockIdx m with i.val + 1 ≠ m, ((m : ℤ) - tent m (i.val + 1)) * D i) =
        ∑ i : BlockIdx m, ((m : ℤ) - tent m (i.val + 1)) * D i := by
      rw [sum_filter]
      apply sum_congr rfl
      intro i _
      split
      · rfl
      · next hi =>
        have ht : tent m (i.val + 1) = m := by unfold tent; omega
        rw [ht,sub_self,zero_mul]
    unfold raw weighted
    rw [h]
    simp_rw [sub_mul (m : ℤ),sum_sub_distrib,← mul_sum]
    ring
  refine ⟨?_,he,hw⟩
  unfold total
  rw [← discrepancy_sum,he]
  simp_rw [schedule_discrepancy hm]
  rw [← mul_sum,sum_sub_distrib,sum_middle hm]

theorem four_pairs (i : BlockIdx 2) (a : Fin 3) (ha : a = 0 ∨ a = 1) :
    (∑ b, if splitLengths i a b = 4 then (1 : ℤ) else 0) =
      2 * (if i = 0 ∧ a = 1 then 1 else 0) := by
  rcases ha with rfl | rfl <;> fin_cases i <;> simp only [splitLengths,parts_sum] <;> decide

theorem thirty_lengths (f : ℕ → ℤ) :
    (∑ k : CircuitIdx 2, f (lengths 2 k)) = f 3 + f 4 + f 5 + f 5 + f 6 + f 7 := by
  rw [Fintype.sum_prod_type,Fin.sum_univ_three]
  simp [lengths]
  ring

theorem four_count (p : Fin q × BlockIdx 2 → Fin 3) (h : ∀ j, p j = 0 ∨ p j = 1) :
    (∑ k : Fin q × CircuitIdx 2, if lengths 2 k.2 = 4 then (1 : ℤ) else 0) = q ∧
    (∑ u : (Fin q × BlockIdx 2) × Bool, if splitLengths u.1.2 (p u.1) u.2 = 4 then (1 : ℤ) else 0) =
      2 * ∑ j : Fin q × BlockIdx 2, if j.2 = 0 ∧ p j = 1 then 1 else 0 := by
  constructor
  · rw [Fintype.sum_prod_type]
    have he := thirty_lengths (fun x => if x = 4 then 1 else 0)
    simp at he
    simp [he]
  · rw [Fintype.sum_prod_type, mul_sum]
    exact sum_congr rfl fun j _ => four_pairs j.2 (p j) (h j)

theorem thirty_schedule (i : BlockIdx 2) :
    schedule 2 1 (0,i) = 0 ∧ schedule 2 1 (1,i) = 1 := by
  fin_cases i <;> decide

theorem thirty_supplied (f : ℕ → ℤ) :
    (∑ u : (Fin (2 * 1) × BlockIdx 2) × Bool,
      f (splitLengths u.1.2 (schedule 2 1 u.1) u.2)) =
      2 * (f 3 + f 4 + f 5 + f 5 + f 6 + f 7) := by
  rw [schedule_exact le_rfl,Fintype.sum_prod_type]
  simp [thirty_lengths]

end ATG.Cancellation.GHZ
