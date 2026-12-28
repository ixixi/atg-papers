module

public import ATG.E.Depth

/-! Successive nonnegative weights bound a whole stage when on each
line an admissible stationary weight lies between them. Its choice can
depend on the line, even at the same intersection. -/

@[expose] public section

namespace ATG.Projective
open Matrix Finset

def score (U s : Quad → ℕ) : ℕ := ∑ w, U w * s w

def clamped (U V : Quad → ℕ) (z : ℕ) (w : Quad) := min (U w) (max z (V w))

def Bridge (U V : Quad → ℕ) (C : Fin 4 → Triple → ℕ) : Prop :=
  (∀ a b c d : Letter, V (a,b,c,d) ≤ U (a,b,c,d)) ∧
  ∀ (j : Fin 4) (b c d : Letter),
    let t := (b,c,d)
    let z := C j t
    z ≤ 21 ∧ (∑ a, variation z (clamped U V z (place4 j t a))) ≤ z

instance bridgeDec (U V : Quad → ℕ) (C : Fin 4 → Triple → ℕ) : Decidable (Bridge U V C) := by
  unfold Bridge
  infer_instance

theorem score_line (U : Quad → ℕ) (j : Fin 4) (t : Triple) (s : Letter → ℕ) :
    score U (extend4 j t s) = ∑ a, U (place4 j t a) * s a := by
  have h (w : Quad) : rotate4 j (rotateEquiv j w) = w := (rotateEquiv j).left_inv w
  unfold score
  rw [← Equiv.sum_comp (rotateEquiv j), Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  rw [Fintype.sum_eq_single t]
  · simp only [extend4, h, ite_true]; rfl
  · intro u hu
    simp [extend4, h, Ne.symm hu]

theorem score_add (U s t : Quad → ℕ) : score U (s+t) = score U s + score U t := by
  simp [score, mul_add, Finset.sum_add_distrib]

theorem score_mono {U V s t : Quad → ℕ} (h : V ≤ U) (a : t ≤ s) : score V t ≤ score U s :=
  Finset.sum_le_sum fun w _ => Nat.mul_le_mul (h w) (a w)

theorem score_volume (U s : Quad → ℕ) : score U s = volume4 (fun w => U w * s w) := by
  simp only [score, volume4, Fintype.sum_prod_type]

theorem score_launch (U : Quad → ℕ) (q : ℕ) : score U (launch q) = score U (launch 1) * q := by
  simp only [score, launch, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro w _
  ring

theorem score_goal (V : Quad → ℕ) (p : ℕ) : score V (goal4 p) = score V (goal4 1) * p := by
  simp only [score, goal4, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro w _
  ring

variable {K : Type*} [Field K] {D : Letter → Plane K}
variable {U V s t : Quad → ℕ} {C : Fin 4 → Triple → ℕ}

theorem Layer.score_le (hd : Six D) (h : Layer D s t) (a : Bridge U V C) :
    score V t ≤ score U s := by
  have hle : V ≤ U := fun ⟨i,j,k,l⟩ => a.1 i j k l
  induction h with
  | thin b => exact score_mono hle b
  | parallel _ _ r q =>
    rw [score_add, score_add]
    exact Nat.add_le_add r q
  | @line j b s t r =>
    rw [score_line, score_line]
    let z := C j b
    let X := clamped U V z
    have hx (w : Quad) : V w ≤ X w := le_min (hle w) (le_max_right _ _)
    have hy (w : Quad) : X w ≤ U w := min_le_left _ _
    calc
      _ ≤ ∑ i, X (place4 j b i) * t i :=
        Finset.sum_le_sum fun i _ => Nat.mul_le_mul_right _ (hx _)
      _ ≤ ∑ i, X (place4 j b i) * s i :=
        line_value hd r _ (a.2 j b.1 b.2.1 b.2.2).2
      _ ≤ _ := Finset.sum_le_sum fun i _ => Nat.mul_le_mul_right _ (hy _)

inductive WeightPath : ℕ → (Quad → ℕ) → (Quad → ℕ) → Prop
  | stop (U : Quad → ℕ) : WeightPath 0 U U
  | step {h : ℕ} {U V W : Quad → ℕ} {C : Fin 4 → Triple → ℕ}
      (a : Bridge U V C) (b : WeightPath h V W) : WeightPath (h+1) U W

theorem Depth.score_le (hd : Six D) {h : ℕ} (r : Depth D h s t)
    (a : WeightPath h U V) : score V t ≤ score U s := by
  induction r generalizing U with
  | zero b =>
    cases a
    exact score_mono le_rfl b
  | step l _ ih =>
    cases a with
    | step x y => exact (ih y).trans (l.score_le hd x)

theorem Depth.ratio (hd : Six D) {h q p u v : ℕ} (r : Depth D h (launch q) (goal4 p))
    (a : WeightPath h U V)
    (b : volume4 (fun w => U w * launch 1 w) = u ∧
      volume4 (fun w => V w * goal4 1 w) = v) : v * p ≤ u * q := by
  have hn := r.score_le hd a
  rw [score_launch, score_goal, score_volume, score_volume, b.1, b.2] at hn
  exact hn

def holeStart (w : Quad) : ℕ :=
  if (if w.1 = 2 then 1 else 0) + (if w.2.1 = 2 then 1 else 0) +
     (if w.2.2.1 = 3 then 1 else 0) + (if w.2.2.2 = 3 then 1 else 0) ≥ 3 then 1 else 0

def holeEnd (w : Quad) : ℕ := if w = (2,2,3,3) then 1 else 0
def holeCenter (j : Fin 4) (t : Triple) : ℕ := if t = (rotate4 j (2,2,3,3)).2 then 1 else 0

set_option maxHeartbeats 8000000 in
theorem hole_bridge : Bridge holeStart holeEnd holeCenter := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem hole_totals :
    volume4 (fun w => holeStart w * launch 1 w) = 0 ∧
    volume4 (fun w => holeEnd w * goal4 1 w) = 1 := by decide +kernel

theorem no_one_stage (hd : Six D) {q p : ℕ} (r : Depth D 1 (launch q) (goal4 p)) : p = 0 := by
  have h := r.ratio hd (.step hole_bridge (.stop _)) hole_totals
  omega

end ATG.Projective
