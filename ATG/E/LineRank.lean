module

public import ATG.E.FourLines
public import ATG.D.Catalyst

/-! A necessary inequality for *any* exact label transformation on a line.
The two flattenings replace a generic full-support contraction. -/

@[expose] public section

namespace ATG.Projective
open Finset Matrix
noncomputable section

variable {K : Type*} [Field K] {D : Letter → Plane K}
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

theorem six_nonzero (hd : Six D) (i : Letter) : D i ≠ 0 := by
  obtain ⟨j,hj⟩ := exists_ne i
  intro h
  exact hd j i hj (by simp [h, bracket])

theorem full_labels (v : X → Plane K) (w : Y → Plane K) (hw : ∀ i, w i ≠ 0)
    (A B : Matrix Y X K) (he : image v A B = diagonal w) :
    Fintype.card Y ≤ (liftLabel Unit A).rank ∧
      Fintype.card Y ≤ (liftLabel Unit B)ᵀ.rank := by
  have hr (i : Y) : 0 < (rowTest (w i)).rank :=
    positive_rank (fun h => hw i (funext fun k => congrFun (congrFun h ()) k))
  have hc (i : Y) : 0 < (colTest (w i)).rank :=
    positive_rank (fun h => hw i (funext fun k => congrFun (congrFun h k) ()))
  constructor
  · calc
      Fintype.card Y = ∑ _ : Y, 1 := by simp
      _ ≤ ∑ i, (rowTest (w i)).rank := sum_le_sum fun i _ => hr i
      _ = (probe rowTest (diagonal w)).rank := by rw [probe_diagonal, rank_blocks]
      _ ≤ _ := by
        rw [← he, probe_image]
        exact (rank_mul_le_left ..).trans (rank_mul_le_left ..)
  · calc
      Fintype.card Y = ∑ _ : Y, 1 := by simp
      _ ≤ ∑ i, (colTest (w i)).rank := sum_le_sum fun i _ => hc i
      _ = (probe colTest (diagonal w)).rank := by rw [probe_diagonal, rank_blocks]
      _ ≤ _ := by
        rw [← he, probe_image]
        exact rank_mul_le_right ..

variable {A : Type} [Fintype A] [DecidableEq A] {d : A → Plane K}

omit [DecidableEq X] in
theorem census_total (f : X → A) : ∑ z, census f z = Fintype.card X := by
  unfold census
  rw [Finset.sum_comm]
  simp

omit [DecidableEq X] [Fintype A] in
theorem census_probe (hd : ∀ a b, a ≠ b → bracket (d a) (d b) ≠ 0) (f : X → A) (a : A) :
    (∑ i, (scalar (perp (d a)) (d (f i))).rank) + census f a = Fintype.card X := by
  simp only [rank_scalar, census, ← sum_add_distrib]
  have h (i : X) : survives (perp (d a)) (d (f i)) + (if f i = a then 1 else 0) = 1 := by
    by_cases hi : f i = a
    · rw [ite_eq_left hi, hi, survives, ite_eq_left (perp_self _)]
    · have hh : ∑ k, perp (d a) k * d (f i) k ≠ 0 := by
        simpa [bracket, perp, sub_eq_add_neg] using hd a (f i) (Ne.symm hi)
      rw [ite_eq_right hi, survives, ite_eq_right hh, add_zero]
  simp [h]

theorem alphabet_losses (hn : ∀ i, d i ≠ 0) (hd : ∀ a b, a ≠ b → bracket (d a) (d b) ≠ 0) {s t : A → ℕ} (h : Realizes K d s t) :
    (∑ a, t a) ≤ ∑ a, s a ∧
    ∀ z, s z + (∑ a, t a) ≤ t z + ∑ a, s a ∧
      t z + (∑ a, t a) ≤ s z + ∑ a, s a := by
  classical
  obtain ⟨I,J,_,_,f,g,rfl,rfl,A,B,hAB⟩ := h
  have he : image (d ∘ f) A B = diagonal (d ∘ g) := by
    ext a b k
    by_cases ha : a = b <;> simp [hAB, ha]
  have ⟨ha,hb⟩ := full_labels _ _ (fun i => hn (g i)) A B he
  rw [census_total, census_total]
  refine ⟨ha.trans (by simpa using (liftLabel Unit A).rank_le_card_width), ?_⟩
  intro z
  let M := scalar (perp (d z))
  let P := blockDiagonal fun a => M ((d ∘ f) a)
  let U := liftLabel Unit A
  let V := (liftLabel Unit B)ᵀ
  have hp : P.rank + census f z = Fintype.card I := by
    unfold P; rw [rank_blocks]
    exact census_probe hd f z
  have hq : (U * P * V).rank + census g z = Fintype.card J := by
    change (liftLabel Unit A * blockDiagonal (fun a => M ((d ∘ f) a)) *
      (liftLabel Unit B)ᵀ).rank + _ = _
    rw [← probe_image, he, probe_diagonal, rank_blocks]
    exact census_probe hd g z
  have h1 := rank_mul_ge U P
  have h2 := rank_mul_ge (U * P) V
  have h3 := (rank_mul_le_left (U * P) V).trans (rank_mul_le_right U P)
  simp only [Fintype.card_prod, Fintype.card_unit, one_mul] at h1 h2
  change Fintype.card J ≤ U.rank at ha
  change Fintype.card J ≤ V.rank at hb
  omega

theorem line_losses (hd : Six D) {s t : Letter → ℕ} (h : Realizes K D s t) :
    (∑ a, t a) ≤ ∑ a, s a ∧
    ∀ z, s z + (∑ a, t a) ≤ t z + ∑ a, s a ∧
      t z + (∑ a, t a) ≤ s z + ∑ a, s a :=
  alphabet_losses (six_nonzero hd) hd h

def variation (c x : ℕ) := (x - c) + (c - x)

theorem letter_value (c x s t m n : ℕ)
    (hs : s + n ≤ t + m) (ht : t + n ≤ s + m) :
    x * t + c * s + variation c x * n ≤ x * s + c * t + variation c x * m := by
  by_cases h : c ≤ x
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    have hh := Nat.mul_le_mul_left k ht
    simp only [variation, Nat.add_sub_cancel_left, Nat.sub_eq_zero_of_le (Nat.le_add_right c k),
      add_zero, add_mul, mul_add] at hh ⊢
    omega
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge h)
    have hh := Nat.mul_le_mul_left k hs
    simp only [variation, Nat.add_sub_cancel_left, Nat.sub_eq_zero_of_le (Nat.le_add_right x k),
      zero_add, add_mul, mul_add] at hh ⊢
    omega

theorem line_value (hd : Six D) {s t : Letter → ℕ} (h : Realizes K D s t)
    (w : Letter → ℕ) {c : ℕ} (hw : (∑ a, variation c (w a)) ≤ c) :
    ∑ a, w a * t a ≤ ∑ a, w a * s a := by
  obtain ⟨hs,hst⟩ := line_losses hd h
  have hv := Finset.sum_le_sum (s := univ) fun a _ =>
    letter_value c (w a) _ _ _ _ (hst a).1 (hst a).2
  simp only [Finset.sum_add_distrib, ← mul_sum, ← sum_mul] at hv
  let d := ∑ a, variation c (w a)
  have he : d + (c-d) = c := Nat.add_sub_of_le hw
  have hc := Nat.mul_le_mul_left (c-d) hs
  have h1 := congrArg (fun u => u * ∑ a, s a) he
  have h2 := congrArg (fun u => u * ∑ a, t a) he
  simp only [add_mul] at h1 h2
  unfold d at hc h1 h2
  omega

end
end ATG.Projective
