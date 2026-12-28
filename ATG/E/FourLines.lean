module

public import ATG.E.Frames

/-! Parallel interpolation on lines of a four-dimensional grid.
A row may use several moves with integer multiplicities. -/

@[expose] public section

namespace ATG.Projective
open Finset Matrix
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable {L : Type} [DecidableEq L] {d : L → V} {p q : L → ℕ}

theorem Realizes.repeat (h : Realizes K d p q) (m : ℕ) :
    Realizes K d (fun w => m * p w) (fun w => m * q w) := by
  induction m with
  | zero => simp only [zero_mul]; exact realizes_empty
  | succ m ih =>
    simpa only [Nat.succ_mul, Pi.add_def] using ih.parallel h

def Op.takeAt (op : Op) (x : Letter) : ℕ :=
  match op with
  | .drop a => if a = x then 1 else 0
  | .pair a b _ => (if a = x then 1 else 0) + (if b = x then 1 else 0)
  | .triple a b c _ _ =>
    (if a = x then 1 else 0) + ((if b = x then 1 else 0) + (if c = x then 1 else 0))

def Op.putAt (op : Op) (x : Letter) : ℕ :=
  match op with
  | .drop _ => 0
  | .pair _ _ t => if t = x then 1 else 0
  | .triple _ _ _ t u => (if t = x then 1 else 0) + (if u = x then 1 else 0)

variable {D : Letter → Plane K}

theorem op_realizes (hd : Six D) (o : Op) (h : o.good) :
    Realizes K D o.takeAt o.putAt := by
  cases o with
  | drop a =>
    refine ⟨Unit, Empty, inferInstance, inferInstance, fun _ => a, Empty.elim, ?_, ?_,
      0, 0, fun b => b.elim⟩
    · funext x; simp [census, Op.takeAt]
    · funext x; simp [census, Op.putAt]
  | pair a b t =>
    have ha : a ≠ b := by simpa [Op.good] using h
    refine ⟨Fin 2, Fin 1, inferInstance, inferInstance, ![a,b], ![t], ?_, ?_, ?_⟩
    · funext x; simp only [census, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]; rfl
    · funext x; simp only [census, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]; rfl
    · convert moves_pair (hd a b ha) (D t) using 1 <;>
        funext x <;> fin_cases x <;> rfl
  | triple a b c t u =>
    have ha : ((a ≠ b ∧ a ≠ c) ∧ b ≠ c) ∧ t ≠ u := by simpa [Op.good] using h
    refine ⟨Fin 3, Fin 2, inferInstance, inferInstance, ![a,b,c], ![t,u], ?_, ?_, ?_⟩
    · funext x; simp only [census, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]; rfl
    · funext x; simp only [census, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]; rfl
    · convert moves_triple (hd a b ha.1.1.1) (hd a c ha.1.1.2) (hd b c ha.1.2)
        (hd t u ha.2) using 1 <;> funext x <;> fin_cases x <;> rfl

abbrev Row := List (ℕ × Op)
abbrev Quad := Letter × Triple
abbrev Batch := Triple → Row

def rowCount (f : Op → Letter → ℕ) : Row → Letter → ℕ
  | [], _ => 0
  | (n,o) :: l, x => n * f o x + rowCount f l x

theorem row_realizes (hd : Six D) (l : Row) (h : l.all (fun s => s.2.good)) :
    Realizes K D (rowCount Op.takeAt l) (rowCount Op.putAt l) := by
  induction l with
  | nil => exact realizes_empty
  | cons s l ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    exact ((op_realizes hd s.2 h.1).repeat s.1).parallel (ih h.2)

def rotate4 (j : Fin 4) (w : Quad) : Quad :=
  let (a,b,c,e) := w
  if j = 0 then (a,b,c,e) else if j = 1 then (b,c,e,a)
    else if j = 2 then (c,e,a,b) else (e,a,b,c)

theorem rotate4_back (j : Fin 4) (w : Quad) : rotate4 (-j) (rotate4 j w) = w := by
  fin_cases j <;> rfl

def direction4 (D : Letter → Plane K) (w : Quad) : Space K 4 :=
  fun k => D w.1 (k 0) * D w.2.1 (k 1) * D w.2.2.1 (k 2) * D w.2.2.2 (k 3)

def insert4 (D : Letter → Plane K) (j : Fin 4) (t : Triple) :
    Plane K →ₗ[K] Space K 4 where
  toFun v k :=
    let (b,c,e) := t
    if j = 0 then v (k 0) * D b (k 1) * D c (k 2) * D e (k 3)
    else if j = 1 then D e (k 0) * v (k 1) * D b (k 2) * D c (k 3)
    else if j = 2 then D c (k 0) * D e (k 1) * v (k 2) * D b (k 3)
    else D b (k 0) * D c (k 1) * D e (k 2) * v (k 3)
  map_add' v w := by
    funext k
    fin_cases j <;> simp [add_mul, mul_add]
  map_smul' x v := by
    funext k
    fin_cases j <;> simp <;> ring

def place4 (j : Fin 4) (t : Triple) (a : Letter) : Quad := rotate4 (-j) (a,t)

theorem place4_direction (D : Letter → Plane K) (j : Fin 4) (t : Triple) (a : Letter) :
    direction4 D (place4 j t a) = insert4 D j t (D a) := by
  fin_cases j <;> rfl

def extend4 (j : Fin 4) (t : Triple) (m : Letter → ℕ) (w : Quad) : ℕ :=
  if t = (rotate4 j w).2 then m (rotate4 j w).1 else 0

theorem census_place4 {X : Type} [Fintype X] (g : X → Letter) (j : Fin 4) (t : Triple) :
    census (place4 j t ∘ g) = extend4 j t (census g) := by
  funext w
  have he (a : Letter) : place4 j t a = w ↔ (a,t) = rotate4 j w := by
    constructor
    · rintro rfl
      unfold place4
      fin_cases j <;> rfl
    · intro ha
      rw [place4, ha, rotate4_back]
  simp only [census, extend4, Function.comp_apply, he]
  obtain ⟨a,b⟩ := rotate4 j w
  by_cases ht : t = b <;> simp [ht]

theorem line4_realizes (j : Fin 4) (t : Triple) {s r : Letter → ℕ} (h : Realizes K D s r) :
    Realizes K (direction4 D) (extend4 j t s) (extend4 j t r) := by
  obtain ⟨X,Y,_,_,f,g,rfl,rfl,hm⟩ := h
  rw [← census_place4, ← census_place4]
  apply Realizes.of_moves
  simpa only [Function.comp_def, place4_direction] using hm.map (insert4 D j t)

def batchCount (f : Op → Letter → ℕ) (j : Fin 4) (l : Batch) (w : Quad) : ℕ :=
  rowCount f (l (rotate4 j w).2) (rotate4 j w).1

def Valid (l : Batch) : Prop :=
  ∀ a b c : Letter, (l (a,b,c)).all fun s => s.2.good

instance validDec (l : Batch) : Decidable (Valid l) := by
  unfold Valid
  infer_instance

/-- Exact operations on a single line, closed under disjoint union and composition. -/
inductive Routine (D : Letter → Plane K) : (Quad → ℕ) → (Quad → ℕ) → Prop
  | line (j : Fin 4) (t : Triple) {s r : Letter → ℕ} (h : Realizes K D s r) :
      Routine D (extend4 j t s) (extend4 j t r)
  | keep (s : Quad → ℕ) : Routine D s s
  | parallel {s r s' r'} (a : Routine D s r) (b : Routine D s' r') :
      Routine D (s + s') (r + r')
  | compose {s r u} (a : Routine D s r) (b : Routine D r u) : Routine D s u

theorem Routine.realizes {s r : Quad → ℕ} (h : Routine D s r) :
    Realizes K (direction4 D) s r := by
  induction h with
  | line j t a => exact line4_realizes j t a
  | keep s => exact realizes_keep _ _
  | parallel _ _ a b => exact a.parallel b
  | compose _ _ a b => exact a.compose b

theorem routine_sum {s t : Triple → Quad → ℕ}
    (h : ∀ i, Routine D (s i) (t i)) : Routine D (∑ i, s i) (∑ i, t i) := by
  suffices ∀ u : Finset Triple, Routine D (∑ i ∈ u, s i) (∑ i ∈ u, t i) from this _
  intro u
  induction u using Finset.induction_on with
  | empty => simpa only [sum_empty] using (Routine.keep (D := D) 0)
  | @insert i u hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (h i).parallel ih

theorem batch_routine (hd : Six D) (j : Fin 4) {l : Batch} (h : Valid l) :
    Routine D (batchCount Op.takeAt j l) (batchCount Op.putAt j l) := by
  have eqn (f : Op → Letter → ℕ) :
      (∑ t, extend4 j t (rowCount f (l t))) = batchCount f j l := by
    funext w
    simp [extend4, batchCount]
  rw [← eqn, ← eqn]
  apply routine_sum
  rintro ⟨a,b,c⟩
  exact Routine.line j _ (row_realizes hd _ (h a b c))

def Covers4 (u v s r : Quad → ℕ) : Prop := ∀ a b c e : Letter,
  let w := (a,b,c,e)
  u w ≤ s w ∧ s w - u w + v w = r w

instance covers4Dec (u v s r : Quad → ℕ) : Decidable (Covers4 u v s r) := by
  unfold Covers4
  infer_instance

theorem cover_routine {u v s r : Quad → ℕ} (h : Routine D u v)
    (hc : Covers4 u v s r) : Routine D s r := by
  have hs : (s - u) + u = s := by
    funext ⟨a,b,c,e⟩
    exact Nat.sub_add_cancel (hc a b c e).1
  have hr : (s - u) + v = r := by
    funext ⟨a,b,c,e⟩
    exact (hc a b c e).2
  exact hs ▸ hr ▸ (Routine.keep (D := D) (s - u)).parallel h

def cycleCount (f : Op → Letter → ℕ) (l : Batch) : Quad → ℕ :=
  batchCount f 0 l + batchCount f 1 l + batchCount f 2 l + batchCount f 3 l

theorem cycle_routine (hd : Six D) {l : Batch} {s r : Quad → ℕ}
    (h : Valid l ∧ Covers4 (cycleCount Op.takeAt l) (cycleCount Op.putAt l) s r) :
    Routine D s r :=
  cover_routine ((((batch_routine hd 0 h.1).parallel (batch_routine hd 1 h.1)).parallel
    (batch_routine hd 2 h.1)).parallel (batch_routine hd 3 h.1)) h.2

def fourth (S : Letter → Bool) (w : Quad) : ℕ :=
  if S w.1 && S w.2.1 && S w.2.2.1 && S w.2.2.2 then 1 else 0

def launch (q : ℕ) (w : Quad) : ℕ := q * (fourth firstSet w + fourth secondSet w)
def goal4 (p : ℕ) (w : Quad) : ℕ := p * fourth outputSet w

def rows4 (T : Letter → Letter → Letter → Row) : Batch :=
  fun x => T x.1 x.2.1 x.2.2

/-- Each block of six entries is a base-b numeral with first letter least significant. -/
def digits4 (b : ℕ) (T : Letter → Letter → Letter → ℕ) (w : Quad) : ℕ :=
  (T w.2.1 w.2.2.1 w.2.2.2 / b^w.1.val) % b

def volume4 (s : Quad → ℕ) : ℕ :=
  ∑ a : Letter, ∑ b : Letter, ∑ c : Letter, ∑ e : Letter, s (a,b,c,e)

end ATG.Projective
