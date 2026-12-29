module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-! Lengths of the blocks and target circuits for a prescribed divisor. -/

@[expose] public section

namespace ATG.Cancellation.GHZ

open Finset

/-- The paper uses the index j = i + 1. -/
abbrev BlockIdx (m : ℕ) := Fin (2 * m - 1)

abbrev CircuitIdx (m : ℕ) := BlockIdx m × Bool

/-- The first part gives the unequal split, the second the equal split.
The third is shorter than any target circuit. -/
def parts (m : ℕ) (i : BlockIdx m) (a : Fin 3) : ℕ :=
  if a = 0 then m + 1 + (if i.val + 1 = m then 0 else i.val)
  else if a = 1 then m + 1 + (i.val + 1)
  else if i.val + 1 = m then m else 1

/-- The two adjacent lengths, with true indicating the smaller. -/
def lengths (m : ℕ) (k : CircuitIdx m) : ℕ :=
  m + 1 + (if k.2 then k.1.val else k.1.val + 2)

variable {m : ℕ}

theorem card_blocks (m : ℕ) : Fintype.card (BlockIdx m) = 2 * m - 1 :=
  Fintype.card_fin _

theorem card_circuits (hm : 2 ≤ m) : Fintype.card (CircuitIdx m) = 4 * m - 2 := by
  rw [Fintype.card_prod, card_blocks, Fintype.card_bool]
  omega

theorem parts_pos (hm : 2 ≤ m) (j : BlockIdx m) (a : Fin 3) : 0 < parts m j a := by
  unfold parts
  split_ifs <;> omega

theorem parts_pair (hm : 2 ≤ m) (j : BlockIdx m) (a b : Fin 3) (hab : a ≠ b) :
    3 ≤ parts m j a + parts m j b := by
  have hbig (v : Fin 3) (hv : v ≠ 2) : 3 ≤ parts m j v := by
    unfold parts
    split_ifs <;> omega
  by_cases ha : a = 2
  · exact le_add_left (hbig b (by omega))
  · exact le_add_right (hbig a ha)

theorem lengths_bound (k : CircuitIdx m) : m + 1 ≤ lengths m k ∧ lengths m k ≤ 3 * m + 1 := by
  unfold lengths
  split <;> omega

theorem lengths_min (hm : 2 ≤ m) (k : CircuitIdx m) : 3 ≤ lengths m k :=
  le_trans (by omega) (lengths_bound k).1

theorem parts_sum (i : BlockIdx m) :
    (∑ a, parts m i a) = 2 * (m + 1 + (i.val + 1)) := by
  rw [Fin.sum_univ_three]
  simp [parts]
  split <;> omega

theorem lengths_sum (i : BlockIdx m) :
    (∑ b, lengths m (i, b)) = 2 * (m + 1 + (i.val + 1)) := by
  simp [lengths]
  omega

theorem double_sum (hm : 2 ≤ m) :
    (∑ i : BlockIdx m, 2 * (m + 1 + (i.val + 1))) = 8 * m ^ 2 - 2 := by
  simp_rw [show ∀ i : BlockIdx m, 2 * (m + 1 + (i.val + 1)) =
    2 * (m + 2) + i.val * 2 from fun i => by omega]
  rw [sum_add_distrib, sum_const, card_univ, card_blocks, smul_eq_mul, ← sum_mul,
    Fin.sum_univ_eq_sum_range (fun i => i), sum_range_id_mul_two]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [show 2 * (2 + d) - 1 = 3 + 2 * d by omega, show 3 + 2 * d - 1 = 2 + 2 * d by omega]
  apply Nat.eq_sub_of_add_eq
  ring

theorem parts_total (hm : 2 ≤ m) : (∑ j, ∑ a, parts m j a) = 8 * m ^ 2 - 2 := by
  simp_rw [parts_sum]
  exact double_sum hm

theorem lengths_total (hm : 2 ≤ m) : (∑ k, lengths m k) = 8 * m ^ 2 - 2 := by
  rw [Fintype.sum_prod_type]
  simp_rw [lengths_sum]
  exact double_sum hm

theorem parts_rank_total (hm : 2 ≤ m) :
    (∑ j, ((∑ a, parts m j a) - 2)) = 8 * m ^ 2 - 4 * m := by
  have h : (∑ j, ((∑ a, parts m j a) - 2)) + ∑ _ : BlockIdx m, 2 = 8 * m ^ 2 - 2 := by
    rw [← sum_add_distrib, ← parts_total hm]
    apply sum_congr rfl
    intro j _
    rw [parts_sum]
    omega
  rw [sum_const, card_univ, card_blocks, smul_eq_mul] at h
  omega

theorem lengths_rank_total (hm : 2 ≤ m) :
    (∑ k, (lengths m k - 1)) = 8 * m ^ 2 - 4 * m := by
  have h : (∑ k, (lengths m k - 1)) + ∑ _ : CircuitIdx m, 1 = 8 * m ^ 2 - 2 := by
    rw [← sum_add_distrib, ← lengths_total hm]
    apply sum_congr rfl
    intro k _
    have := lengths_min hm k
    omega
  rw [sum_const, card_univ, card_circuits hm, smul_eq_mul] at h
  omega

end ATG.Cancellation.GHZ
