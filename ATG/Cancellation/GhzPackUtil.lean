module

public import ATG.Cancellation.GhzSizes
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! A discrete second-difference identity for the triangular weights, and tools
for matching labeled finite lists from their multiplicities. -/

@[expose] public section
namespace ATG.Cancellation.GHZ

open Finset

/-- Weight of the length with offset j. -/
def tent (m j : ℕ) := min j (2 * m - j)

theorem tent_le (m j : ℕ) : tent m j ≤ m := by
  unfold tent
  omega

/-- Centered second difference, with center i + 1. -/
def secondDiff (f : ℕ → ℤ) (i : ℕ) : ℤ :=
  f i + f (i + 2) - 2 * f (i + 1)

/-- Change of the central pair to the two endpoints. -/
def endpointDiff (m : ℕ) (f : ℕ → ℤ) : ℤ :=
  f 0 + f (2 * m) - 2 * f m

variable {m : ℕ}

theorem tent_second (hm : 2 ≤ m) (i : BlockIdx m) :
    secondDiff (fun j => tent m j) i.val =
      if i.val + 1 = m then -2 else 0 := by
  simp only [secondDiff, tent]
  split <;> omega

theorem tent_endpoint (hm : 2 ≤ m) :
    endpointDiff m (fun j => tent m j) = -2 * (m : ℤ) := by
  simp only [endpointDiff, tent]
  omega

/-- The boundary term for summation by parts on the two linear intervals. -/
def boundary (m : ℕ) (f : ℕ → ℤ) (i : ℕ) : ℤ :=
  if i < m then i * (f (i + 1) - f i) - f i
  else (2 * (m : ℤ) - i) * (f (i + 1) - f i) + f i

theorem weighted_step (f : ℕ → ℤ) (i : BlockIdx m) :
    (tent m (i.val + 1) : ℤ) * secondDiff f i.val =
      boundary m f (i.val + 1) - boundary m f i.val -
        if i.val + 1 = m then 2 * f m else 0 := by
  unfold boundary secondDiff tent
  by_cases hi : i.val < m
  · rw [ite_eq_left hi, min_eq_left (by omega)]
    by_cases h : i.val + 1 = m
    · rw [ite_eq_right (by omega : ¬ i.val + 1 < m), ite_eq_left h, ← congrArg (fun n : ℕ => (n : ℤ)) h, ← congrArg f h]
      push_cast
      ring
    · rw [ite_eq_left (by omega : i.val + 1 < m), ite_eq_right h]
      push_cast
      ring
  · rw [ite_eq_right hi, ite_eq_right (by omega : ¬ i.val + 1 < m), ite_eq_right (by omega : i.val + 1 ≠ m),
      min_eq_right (by omega), Nat.cast_sub (by omega)]
    push_cast
    ring

theorem sum_middle (hm : 2 ≤ m) (a : ℤ) :
    (∑ i : BlockIdx m, if i.val + 1 = m then a else 0) = a := by
  let c : BlockIdx m := ⟨m - 1, by omega⟩
  have hc : c.val + 1 = m := by simp [c]; omega
  rw [sum_eq_single_of_mem c (mem_univ _) (by
    intro j _ hj
    have : j.val + 1 ≠ m := by
      intro h
      exact hj (Fin.ext (by omega))
    exact ite_eq_right this)]
  exact ite_eq_left hc

/-- Applying the weighted second differences to any integer test function
recovers the endpoint difference, including both boundary coefficients. -/
theorem weighted_second (hm : 2 ≤ m) (f : ℕ → ℤ) :
    (∑ i : BlockIdx m, (tent m (i.val + 1) : ℤ) * secondDiff f i.val) =
      endpointDiff m f := by
  simp_rw [weighted_step]
  rw [sum_sub_distrib, sum_middle hm, Fin.sum_univ_eq_sum_range
    (fun i => boundary m f (i + 1) - boundary m f i), sum_range_sub]
  have hlast : boundary m f (2 * m - 1) = f (2 * m) := by
    unfold boundary
    rw [ite_eq_right (by omega), show 2 * m - 1 + 1 = 2 * m by omega,
      Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [hlast]
  simp [boundary, show 0 < m by omega, endpointDiff, add_comm]

/-- Count the two choices made by cutting a finite index set at a threshold. -/
theorem sum_threshold {q n : ℕ} (hn : n ≤ q) (x y : ℤ) :
    (∑ i : Fin q, if i.val < n then x else y) = n * x + ((q : ℤ) - n) * y := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < n then x else y)]
  conv_lhs =>
    rw [← Nat.add_sub_of_le hn, sum_range_add]
  rw [sum_ite_of_true (fun _ h => mem_range.mp h),
    sum_ite_of_false (fun i _ => by omega)]
  simp [Nat.cast_sub hn]

theorem match_by_sums {A B : Type} [Fintype A] [Fintype B] (u : A → ℕ) (v : B → ℕ)
    (h : ∀ f : ℕ → ℤ, (∑ a, f (u a)) = ∑ b, f (v b)) :
    ∃ σ : A ≃ B, ∀ a, v (σ a) = u a := by
  have hc (k : ℕ) : Fintype.card { a // u a = k } = Fintype.card { b // v b = k } := by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    simpa only [sum_boole, Nat.cast_inj] using h (fun t => if t = k then 1 else 0)
  let e (k : ℕ) := Fintype.equivOfCardEq (hc k)
  exact ⟨Equiv.ofFiberEquiv e, Equiv.ofFiberEquiv_map e⟩

end ATG.Cancellation.GHZ
