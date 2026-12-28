module

public import ATG.E.AllLabels
public import ATG.E.FixedInput

/-! Fixed input counts on the six-direction grid. -/

@[expose] public section

namespace ATG.Projective

variable {K : Type*} [Field K] {D : Letter → Plane K} {q p h k r : ℕ}

def lineReach (D : Letter → Plane K) (q p : ℕ) : Prop :=
  ∃ h, Depth D h (launch q) (goal4 p)

theorem grid_translation (hd : Six D) : RepeatsAt (lineReach D) 34320 34608 := by
  apply translation (by decide : 0 < (34320 : ℕ))
  · intro q; exact ⟨0,.zero (fun w => by simp [goal4])⟩
  · rintro q p ⟨h,he⟩
    exact ⟨max h 5,add_labels (he.weaken (le_max_left ..)) ((gain_depth hd).weaken (le_max_right ..))⟩
  · rintro q p ⟨_,he⟩; have := sharp_line_bound hd he.routine; omega

theorem repeat_gain (hd : Six D) (k : ℕ) :
    Depth D 5 (launch (34320*k)) (goal4 (34608*k)) := by
  induction k with
  | zero =>
    exact Depth.weaken (Depth.zero (fun w => by simp [launch,goal4])) (Nat.zero_le _)
  | succ k ih =>
    rw [Nat.mul_succ,Nat.mul_succ]
    exact add_labels ih (gain_depth hd)

def retained (r : ℕ) := if r = 1 then 0 else r

theorem remainder_depth (hd : Six D) (r : ℕ) :
    Depth D 7 (launch r) (goal4 (retained r)) := by
  by_cases h : 2 ≤ r
  · simpa [retained,show r ≠ 1 by omega] using all_depth hd h
  have he : retained r = 0 := by unfold retained; split <;> omega
  rw [he]
  exact Depth.weaken (.zero (fun w => by simp [goal4])) (Nat.zero_le _)

theorem count_depth (hd : Six D) (k r : ℕ) :
    Depth D 7 (launch (34320*k+r)) (goal4 (34608*k+retained r)) :=
  add_labels ((repeat_gain hd k).weaken (by decide)) (remainder_depth hd r)

theorem label_bound (hd : Six D) (hr : r < 34320) (he : lineReach D (34320*k+r) p) :
    p ≤ 34608*k + r + 6*r/715 ∧
    34608*k + r + 6*r/715 ≤ 34608*k + retained r + 287 ∧
    (r = 1 → p ≤ 34608*k+1) := by
  obtain ⟨_,he⟩ := he
  have := sharp_line_bound hd he.routine
  unfold retained
  split <;> omega

theorem count_exact (hd : Six D) (k : ℕ) (hr : r = 0 ∨ 2 ≤ r ∧ r ≤ 119) :
    IsGreatest {p | lineReach D (34320*k+r) p} (34608*k+r) := by
  have he : retained r = r := by unfold retained; split <;> omega
  refine ⟨⟨7,by simpa only [he] using count_depth hd k r⟩,fun p hp => ?_⟩
  have := (label_bound hd (show r < 34320 by omega) hp).1
  omega

variable {x y : Fin 4 → Plane K}

theorem count_ordinary (hx : Configuration x) (hy : Configuration y) (hne : ¬ Equivalent x y)
    (k r : ℕ) : ExactFour hx hy (34320*k+r) (34608*k+retained r) :=
  four_from_routine hx hy (count_depth (alphabet_six hx hy hne) k r).routine

end ATG.Projective
