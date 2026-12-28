module

public import ATG.E.LineValue
public import ATG.E.Eight

/-! Depth counts parallel stages, each allowing any exact label maps on each line.
Projection onto a sublist and pass-through cost no stages. -/

@[expose] public section

namespace ATG.Projective
open Finset Matrix

variable {K : Type*} [Field K] {D : Letter → Plane K}
variable {s t u : Quad → ℕ} {h k : ℕ}

theorem realizes_thin {a b : Letter → ℕ} (hab : b ≤ a) : Realizes K D a b := by
  have h : Realizes K D (a - b) 0 := by
    obtain ⟨X,_,_,_,f,_,hf,_⟩ := realizes_keep D (a - b) (K := K)
    refine ⟨X,Empty,inferInstance,inferInstance,f,Empty.elim,hf,?_,0,0,fun i => i.elim⟩
    ext
    simp [census]
  have he : a - b + b = a := funext fun x => Nat.sub_add_cancel (hab x)
  simpa only [he, zero_add] using h.parallel (realizes_keep D b)

theorem Routine.thin (h : t ≤ s) : Routine D s t := by
  have hs (p : Quad → ℕ) :
      (∑ v : Triple, extend4 0 v (fun a => p (a,v))) = p := by
    funext ⟨a,b,c,e⟩
    simp [extend4, rotate4]
  rw [← hs s, ← hs t]
  apply routine_sum
  intro v
  exact Routine.line _ _ (realizes_thin fun a => h (a,v))

/-- No composition inside a stage. Intersecting lines take disjoint occurrences. -/
inductive Layer (D : Letter → Plane K) : (Quad → ℕ) → (Quad → ℕ) → Prop
  | line (j : Fin 4) (t : Triple) {s r : Letter → ℕ} (h : Realizes K D s r) :
      Layer D (extend4 j t s) (extend4 j t r)
  | thin {s t : Quad → ℕ} (h : t ≤ s) : Layer D s t
  | parallel {s r s' r' : Quad → ℕ} (a : Layer D s r) (b : Layer D s' r') :
      Layer D (s + s') (r + r')

theorem Layer.routine (l : Layer D s t) : Routine D s t := by
  induction l with
  | line j v a => exact Routine.line j v a
  | thin a => exact Routine.thin a
  | parallel _ _ a b => exact a.parallel b

theorem layer_sum {s t : Triple → Quad → ℕ}
    (a : ∀ i, Layer D (s i) (t i)) : Layer D (∑ i, s i) (∑ i, t i) := by
  suffices ∀ v : Finset Triple, Layer D (∑ i ∈ v, s i) (∑ i ∈ v, t i) from this _
  intro v
  induction v using Finset.induction_on with
  | empty => simp only [sum_empty]; exact Layer.thin le_rfl
  | @insert i v hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (a i).parallel ih

theorem batch_layer (hd : Six D) (j : Fin 4) {l : Batch} (h : Valid l) :
    Layer D (batchCount Op.takeAt j l) (batchCount Op.putAt j l) := by
  have eqn (f : Op → Letter → ℕ) :
      (∑ t, extend4 j t (rowCount f (l t))) = batchCount f j l := by
    funext w
    simp [extend4, batchCount]
  rw [← eqn, ← eqn]
  apply layer_sum
  rintro ⟨a,b,c⟩
  exact Layer.line j _ (row_realizes hd _ (h a b c))

theorem Layer.cover {a b : Quad → ℕ} (l : Layer D a b) (hc : Covers4 a b s t) :
    Layer D s t := by
  have hs : (s - a) + a = s := by
    funext ⟨i,j,k,r⟩
    exact Nat.sub_add_cancel (hc i j k r).1
  have ht : (s - a) + b = t := by
    funext ⟨i,j,k,r⟩
    exact (hc i j k r).2
  exact hs ▸ ht ▸ (Layer.thin (D := D) (s := s-a) le_rfl).parallel l

theorem cycle_layer (hd : Six D) {l : Batch}
    (a : Valid l ∧ Covers4 (cycleCount Op.takeAt l) (cycleCount Op.putAt l) s t) :
    Layer D s t :=
  ((((batch_layer hd 0 a.1).parallel (batch_layer hd 1 a.1)).parallel
    (batch_layer hd 2 a.1)).parallel (batch_layer hd 3 a.1)).cover a.2

/-- At most h stages. One may retain any sublist at the end. -/
inductive Depth (D : Letter → Plane K) : ℕ → (Quad → ℕ) → (Quad → ℕ) → Prop
  | zero {s t : Quad → ℕ} (a : t ≤ s) : Depth D 0 s t
  | step {h : ℕ} {s t u : Quad → ℕ} (a : Layer D s t) (b : Depth D h t u) : Depth D (h+1) s u

theorem Depth.routine (a : Depth D h s t) : Routine D s t := by
  induction a with
  | zero b => exact Routine.thin b
  | step b _ ih => exact b.routine.compose ih

theorem Depth.weaken (a : Depth D h s t) (hk : h ≤ k) : Depth D k s t := by
  induction hk with
  | refl => exact a
  | step _ ih => exact Depth.step (Layer.thin le_rfl) ih

theorem Depth.discard (a : Depth D h s t) (b : u ≤ t) : Depth D h s u := by
  induction a with
  | zero ha => exact .zero (b.trans ha)
  | step l _ ih => exact .step l (ih b)

theorem eight_depth (hd : Six D) : Depth D 4 (launch 8) (goal4 8) :=
  .step (cycle_layer hd eightStage1) <| .step (cycle_layer hd eightStage2) <|
  .step (cycle_layer hd eightStage3) <| .step (cycle_layer hd eightStage4) (.zero le_rfl)

theorem gain_depth (hd : Six D) : Depth D 5 (launch 34320) (goal4 34608) :=
  .step (cycle_layer hd gainStage1) <| .step (cycle_layer hd gainStage2) <|
  .step (cycle_layer hd gainStage3) <| .step (cycle_layer hd gainStage4) <|
  .step (cycle_layer hd gainStage5) (.zero le_rfl)

end ATG.Projective
