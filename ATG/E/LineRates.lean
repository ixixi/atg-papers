module

public import ATG.E.Short2
public import ATG.E.Short3
public import ATG.E.Short4
public import ATG.E.Time2
public import ATG.E.Time3
public import ATG.E.Time4
public import ATG.E.FourWords

/-! Sharp rates, in natural-number cross products, at every depth.
The input multiplicity is positive. The output multiplicity can be zero. -/

@[expose] public section

namespace ATG.Projective
open Matrix Finset

variable {K : Type*} [Field K] {D : Letter → Plane K}

/-- The maximum is n/d, attained at the indicated q and p. -/
def MaximumRate (D : Letter → Plane K) (h n d q p : ℕ) : Prop :=
  0 < d ∧ 0 < q ∧ d*p = n*q ∧ Depth D h (launch q) (goal4 p) ∧
  ∀ a b : ℕ, 0 < a → Depth D h (launch a) (goal4 b) → d*b ≤ n*a

theorem depth_zero_or_one (hd : Six D) {h : ℕ} (hh : h ≤ 1) :
    MaximumRate D h 0 1 1 0 := by
  have he : Depth D 0 (launch 1) (goal4 0) := .zero (fun w => by simp [goal4])
  refine ⟨by decide,by decide,rfl,he.weaken (Nat.zero_le h),?_⟩
  intro a b _ r
  simp [no_one_stage hd (r.weaken hh)]

theorem depth_two (hd : Six D) : MaximumRate D 2 35 36 3456 3360 := by
  refine ⟨by decide,by decide,by decide,short2Depth hd,?_⟩
  intro a b _ r
  have := r.ratio hd time2path time2totals
  omega

theorem depth_three (hd : Six D) : MaximumRate D 3 1445 1443 831168 832320 := by
  refine ⟨by decide,by decide,by decide,short3Depth hd,?_⟩
  intro a b _ r
  have := r.ratio hd time3path time3totals
  omega

theorem depth_four (hd : Six D) : MaximumRate D 4 2091 2077 1196352 1204416 := by
  refine ⟨by decide,by decide,by decide,short4Depth hd,?_⟩
  intro a b _ r
  have := r.ratio hd time4path time4totals
  omega

theorem depth_five_plus (hd : Six D) {h : ℕ} (hh : 5 ≤ h) :
    MaximumRate D h 721 715 34320 34608 :=
  ⟨by decide,by decide,by decide,(gain_depth hd).weaken hh,
    fun _ _ _ r => sharp_line_bound hd r.routine⟩

theorem sharp_rates (hd : Six D) :
    MaximumRate D 0 0 1 1 0 ∧ MaximumRate D 1 0 1 1 0 ∧
    MaximumRate D 2 35 36 3456 3360 ∧
    MaximumRate D 3 1445 1443 831168 832320 ∧
    MaximumRate D 4 2091 2077 1196352 1204416 ∧
    ∀ h, 5 ≤ h → MaximumRate D h 721 715 34320 34608 :=
  ⟨depth_zero_or_one hd (by decide),depth_zero_or_one hd le_rfl,
    depth_two hd,depth_three hd,depth_four hd,fun _ h => depth_five_plus hd h⟩

theorem unit_depth (hd : Six D) {h : ℕ} :
    (∃ q : ℕ, 0 < q ∧ Depth D h (launch q) (goal4 q)) ↔ 3 ≤ h := by
  constructor
  · rintro ⟨q,hq,r⟩
    by_contra hn
    have := (depth_two hd).2.2.2.2 q q hq (r.weaken (by omega))
    omega
  · intro hh
    refine ⟨831168,by decide,((short3Depth hd).weaken hh).discard ?_⟩
    intro w
    exact Nat.mul_le_mul_right _ (by decide : 831168 ≤ 832320)

theorem best_depth (hd : Six D) {h : ℕ} :
    (∃ q p : ℕ, 0 < q ∧ 715*p = 721*q ∧ Depth D h (launch q) (goal4 p)) ↔ 5 ≤ h := by
  constructor
  · rintro ⟨q,p,hq,he,r⟩
    by_contra hn
    have := (depth_four hd).2.2.2.2 q p hq (r.weaken (by omega))
    omega
  · intro hh
    exact ⟨34320,34608,by decide,by decide,(gain_depth hd).weaken hh⟩

theorem stationary_limit (hd : Six D) (W : Quad → ℕ)
    (h : ∀ s t, Layer D s t → score W t ≤ score W s) :
    721 * score W (goal4 1) ≤ 715 * score W (launch 1) := by
  have le {d : ℕ} {s t : Quad → ℕ} (r : Depth D d s t) : score W t ≤ score W s := by
    induction r with
    | zero a => exact score_mono le_rfl a
    | step l _ ih => exact ih.trans (h _ _ l)
  have := le (gain_depth hd)
  rw [score_goal, score_launch] at this
  omega

theorem depth_numbers :
    0 < 35 ∧ 35 < 36 ∧ 1443 < 1445 ∧
    1445*2077 < 2091*1443 ∧ 2091*715 < 721*2077 ∧
    10094 = 14*721 ∧ 10010 = 14*715 ∧
    927264 - 860160 = 67104 ∧ 213905088 - 213073920 = 831168 ∧
    308330496 - 308330496 = (0 : ℕ) := by decide

theorem weight_examples :
    wordWeight (3,4,4,4) = 9 ∧ wordWeight (2,5,5,5) = 9 ∧
    (∀ a, lineWeight 0 (0,0,0) a = ![22,22,31,31,20,20] a) ∧
    (∑ a, variation 22 (lineWeight 0 (0,0,0) a)) = 22 := by decide +kernel

theorem bridge_example :
    (∀ a : Letter, time2w0 (a,0,2,4) = ![4,4,4,6,1,6] a ∧
      time2w1 (a,0,2,4) = ![4,4,4,5,0,4] a ∧
      clamped time2w0 time2w1 4 (a,0,2,4) = ![4,4,4,5,1,4] a) ∧
    (∑ a : Letter, variation 4 (clamped time2w0 time2w1 4 (a,0,2,4))) = 4 := by
  decide +kernel

variable {x y : Fin 4 → Plane K}

theorem short_exact (hx : Configuration x) (hy : Configuration y) (hne : ¬ Equivalent x y) :
    ExactFour hx hy 3456 3360 ∧ ExactFour hx hy 831168 832320 ∧
    ExactFour hx hy 1196352 1204416 :=
  ⟨four_from_routine hx hy (short2Depth (alphabet_six hx hy hne)).routine,
    four_from_routine hx hy (short3Depth (alphabet_six hx hy hne)).routine,
    four_from_routine hx hy (short4Depth (alphabet_six hx hy hne)).routine⟩

end ATG.Projective
