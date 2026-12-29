module

public import ATG.Cancellation.GhzTypes
public import ATG.Cancellation.GhzPackUtil

/-! Packing the repeated triples into circuits is equivalent to divisibility. -/

@[expose] public section
namespace ATG.Cancellation.GHZ

open Finset

variable {m q : ℕ}

/-- The output lengths obtained from the part numbered a. -/
def splitLengths (i : BlockIdx m) (a : Fin 3) (b : Bool) : ℕ :=
  if b then parts m i a else (∑ v, parts m i v) - parts m i a

/-- Difference between the requested and supplied sums of an arbitrary integer test. -/
def discrepancy (f : ℕ → ℤ) (i : BlockIdx m) (a : Fin 3) : ℤ :=
  (∑ b, f (lengths m (i,b))) - ∑ b, f (splitLengths i a b)

def shifted (m : ℕ) (f : ℕ → ℤ) (j : ℕ) := f (m + 1 + j)

theorem equal_split (i : BlockIdx m) (b : Bool) :
    splitLengths i 1 b = m + 1 + (i.val + 1) := by
  unfold splitLengths
  rw [parts_sum]
  simp [parts]
  omega

theorem ordinary_split (i : BlockIdx m) (hi : i.val + 1 ≠ m) (b : Bool) :
    splitLengths i 0 b = lengths m (i,b) := by
  unfold splitLengths
  rw [parts_sum]
  simp [parts, lengths, hi]
  split <;> omega

theorem central_split (i : BlockIdx m) (hi : i.val + 1 = m) (b : Bool) :
    splitLengths i 0 b = m + 1 + (if b then 0 else 2 * m) := by
  unfold splitLengths
  rw [parts_sum]
  simp [parts, hi]
  split <;> omega

theorem allowed_split (hm : 2 ≤ m) (i : BlockIdx m) (a : Fin 3)
    (h : m + 1 ≤ parts m i a) : a = 0 ∨ a = 1 := by
  unfold parts at h
  split_ifs at h <;> omega

theorem discrepancy_one (f : ℕ → ℤ) (i : BlockIdx m) :
    discrepancy f i 1 = secondDiff (shifted m f) i.val := by
  simp [discrepancy, equal_split, secondDiff, shifted, lengths, two_mul]

theorem discrepancy_zero (f : ℕ → ℤ) (i : BlockIdx m) :
    discrepancy f i 0 = if i.val + 1 = m then
      secondDiff (shifted m f) i.val - endpointDiff m (shifted m f) else 0 := by
  split
  · next hi =>
      simp [discrepancy, central_split i hi, secondDiff, endpointDiff, shifted, lengths, hi]
  · next hi => simp [discrepancy, ordinary_split i hi]

theorem discrepancy_sum (p : Fin q × BlockIdx m → Fin 3) (f : ℕ → ℤ) :
    (∑ i : BlockIdx m, ∑ t : Fin q, discrepancy f i (p (t,i))) =
      (∑ k : Fin q × CircuitIdx m, f (lengths m k.2)) -
      ∑ u : (Fin q × BlockIdx m) × Bool, f (splitLengths u.1.2 (p u.1) u.2) := by
  rw [sum_comm]
  simp only [discrepancy, sum_sub_distrib, Fintype.sum_prod_type]

/-- The tent test detects exactly the changes of central blocks. -/
def weightTest (m k : ℕ) : ℤ := tent m (k - (m + 1))

theorem weight_discrepancy (hm : 2 ≤ m) (i : BlockIdx m) (a : Fin 3)
    (ha : a = 0 ∨ a = 1) :
    discrepancy (weightTest m) i a =
      (if i.val + 1 = m then (-2 : ℤ) else 0) +
      2 * (m : ℤ) * (if i.val + 1 = m ∧ a = 0 then 1 else 0) := by
  have e : shifted m (weightTest m) = fun j => (tent m j : ℤ) := by
    funext j
    simp [shifted, weightTest]
  rcases ha with rfl | rfl
  · rw [discrepancy_zero, e, tent_second hm, tent_endpoint hm]
    split <;> simp_all
  · rw [discrepancy_one, e, tent_second hm]
    simp

/-- Every packing makes one central change per m copies. -/
theorem central_count (hm : 2 ≤ m) (p : Fin q × BlockIdx m → Fin 3)
    (σ : (Fin q × BlockIdx m) × Bool ≃ Fin q × CircuitIdx m)
    (hs : ∀ j b, lengths m (σ (j,b)).2 = splitLengths j.2 (p j) b) :
    q = m * ∑ i : BlockIdx m, ∑ t : Fin q,
      (if i.val + 1 = m ∧ p (t,i) = 0 then 1 else 0) := by
  have ha (i : BlockIdx m) (t : Fin q) : p (t,i) = 0 ∨ p (t,i) = 1 := by
    apply allowed_split hm i
    have h := (lengths_bound (σ ((t,i),true)).2).1
    rw [hs] at h
    exact h
  have h : (∑ i : BlockIdx m, ∑ t : Fin q,
      discrepancy (weightTest m) i (p (t,i))) = 0 := by
    rw [discrepancy_sum p, ← Equiv.sum_comp σ
      (fun k : Fin q × CircuitIdx m => weightTest m (lengths m k.2))]
    apply sub_eq_zero.mpr
    apply sum_congr rfl
    intro u _
    exact congrArg (weightTest m) (hs u.1 u.2)
  simp_rw [weight_discrepancy hm _ _ (ha _ _), sum_add_distrib, ← mul_sum] at h
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  rw [← mul_sum, sum_middle hm] at h
  apply Nat.cast_injective (R := ℤ)
  push_cast
  linarith


/-- Number of unequal splits at a fixed index in each group of m copies. -/
def switches (i : BlockIdx m) := if i.val + 1 = m then 1 else m - tent m (i.val + 1)

theorem switches_le (hm : 2 ≤ m) (i : BlockIdx m) : switches i ≤ m := by
  unfold switches
  split <;> omega

/-- Make the designated number of switches at each index, in the first copies. -/
def schedule (m r : ℕ) (j : Fin (m * r) × BlockIdx m) : Fin 3 :=
  if j.1.val < switches j.2 * r then 0 else 1

theorem schedule_count (hm : 2 ≤ m) (r : ℕ) (i : BlockIdx m) :
    (∑ t : Fin (m * r), if schedule m r (t,i) = 0 then (1 : ℤ) else 0) =
      (switches i : ℤ) * r := by
  simpa [schedule] using sum_threshold (Nat.mul_le_mul_right r (switches_le hm i)) 1 0

theorem schedule_discrepancy (hm : 2 ≤ m) (r : ℕ) (f : ℕ → ℤ) (i : BlockIdx m) :
    (∑ t : Fin (m * r), discrepancy f i (schedule m r (t,i))) =
      (r : ℤ) * ((tent m (i.val + 1) : ℤ) * secondDiff (shifted m f) i.val -
        if i.val + 1 = m then endpointDiff m (shifted m f) else 0) := by
  simp only [schedule, apply_ite (discrepancy f i)]
  rw [sum_threshold (Nat.mul_le_mul_right r (switches_le hm i)), discrepancy_one, discrepancy_zero]
  by_cases h : i.val + 1 = m
  · have ht : tent m (i.val + 1) = m := by unfold tent; omega
    rw [ht, ite_eq_left h, ite_eq_left h, show switches i = 1 from ite_eq_left h]
    push_cast
    ring
  · rw [ite_eq_right h, ite_eq_right h, show switches i = m - tent m (i.val + 1)
        from ite_eq_right h, Nat.cast_mul, Nat.cast_sub (tent_le m _)]
    push_cast
    ring

theorem schedule_exact (hm : 2 ≤ m) (r : ℕ) (f : ℕ → ℤ) :
    (∑ u : (Fin (m * r) × BlockIdx m) × Bool,
      f (splitLengths u.1.2 (schedule m r u.1) u.2)) =
      ∑ k : Fin (m * r) × CircuitIdx m, f (lengths m k.2) := by
  symm
  apply sub_eq_zero.mp
  rw [← discrepancy_sum]
  simp_rw [schedule_discrepancy hm]
  rw [← mul_sum, sum_sub_distrib, weighted_second hm, sum_middle hm, sub_self, mul_zero]

/-- Exact classification of the lengths attainable on q copies. -/
theorem packing_iff (hm : 2 ≤ m) (q : ℕ) :
    Packing (fun j : Fin q × BlockIdx m => parts m j.2)
      (fun k : Fin q × CircuitIdx m => lengths m k.2) ↔ m ∣ q := by
  constructor
  · rintro ⟨p, σ, hs⟩
    exact ⟨_, central_count hm p σ hs⟩
  · rintro ⟨r, rfl⟩
    obtain ⟨σ, hσ⟩ := match_by_sums
      (fun u : (Fin (m * r) × BlockIdx m) × Bool => splitLengths u.1.2 (schedule m r u.1) u.2)
      (fun k : Fin (m * r) × CircuitIdx m => lengths m k.2) (schedule_exact hm r)
    exact ⟨schedule m r, σ, fun j b => hσ (j,b)⟩

end ATG.Cancellation.GHZ
