module

public import ATG.E.Pencil

/-! Kernel-checkable operations on the six-letter, three-digit grid. -/

@[expose] public section

namespace ATG.Projective
open Finset Matrix
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem realizes_keep {L : Type} [Fintype L] [DecidableEq L] (d : L → V) (s : L → ℕ) :
    Realizes K d s s := by
  let f : (Σ a : L, Fin (s a)) → L := Sigma.fst
  have h : census f = s := by
    funext a
    simp only [census, Fintype.sum_sigma, f]
    rw [Fintype.sum_eq_single a]
    · simp
    · intro b hb
      simp [hb]
  exact ⟨_,_,inferInstance,inferInstance,f,f,h,h,moves_same _⟩

abbrev Letter := Fin 6
abbrev Triple := Letter × Letter × Letter

def direction (d : Letter → Plane K) (w : Triple) : Space K 3 :=
  fun k => d w.1 (k 0) * d w.2.1 (k 1) * d w.2.2 (k 2)

/-- A line is specified by its moving digit and two fixed letters. -/
def line (j : Fin 3) (b c a : Letter) : Triple :=
  if j = 0 then (a,b,c) else if j = 1 then (b,a,c) else (b,c,a)

def lineMap (d : Letter → Plane K) (j : Fin 3) (b c : Letter) :
    Plane K →ₗ[K] Space K 3 where
  toFun v k :=
    if j = 0 then v (k 0) * d b (k 1) * d c (k 2)
    else if j = 1 then d b (k 0) * v (k 1) * d c (k 2)
    else d b (k 0) * d c (k 1) * v (k 2)
  map_add' v w := by
    funext k
    fin_cases j <;> simp [add_mul, mul_add]
  map_smul' x v := by
    funext k
    fin_cases j <;> simp <;> ring

theorem direction_line (d : Letter → Plane K) (j : Fin 3) (b c a : Letter) :
    direction d (line j b c a) = lineMap d j b c (d a) := by
  fin_cases j <;> rfl

inductive Op where
  | drop (a : Letter)
  | pair (a b t : Letter)
  | triple (a b c t u : Letter)

def Op.good : Op → Bool
  | .drop _ => true
  | .pair a b _ => a != b
  | .triple a b c t u => a != b && a != c && b != c && t != u

structure Step where
  j : Fin 3
  b : Letter
  c : Letter
  op : Op

def hit (x w : Triple) : ℕ := if x = w then 1 else 0

def Step.used (s : Step) : Triple → ℕ :=
  let h := fun a => hit (line s.j s.b s.c a)
  match s.op with
  | .drop a => h a
  | .pair a b _ => h a + h b
  | .triple a b c _ _ => h a + (h b + h c)

def Step.made (s : Step) : Triple → ℕ :=
  let h := fun a => hit (line s.j s.b s.c a)
  match s.op with
  | .drop _ => 0
  | .pair _ _ t => h t
  | .triple _ _ _ t u => h t + h u

def Six (d : Letter → Plane K) : Prop := ∀ a b, a ≠ b → bracket (d a) (d b) ≠ 0

theorem step_realizes {d : Letter → Plane K} (hd : Six d) (s : Step) (h : s.op.good) :
    Realizes K (direction d) s.used s.made := by
  obtain ⟨j,b,c,o⟩ := s
  let f := line j b c
  cases o with
  | drop a =>
    let g : Empty → Triple := Empty.elim
    refine ⟨Unit,Empty,inferInstance,inferInstance,(fun _ => f a),g,?_,?_,?_⟩
    · funext x
      simp [census, Step.used, f, hit]
    · funext x
      simp [census, Step.made]
    · exact ⟨0,0,fun a => a.elim⟩
  | pair a a' t =>
    have ha : a ≠ a' := by simpa [Op.good] using h
    refine ⟨Fin 2,Fin 1,inferInstance,inferInstance,![f a,f a'],![f t],?_,?_,?_⟩
    · funext x
      simp only [census,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
      rfl
    · funext x
      simp only [census,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
      rfl
    · have hm := (moves_pair (hd a a' ha) (d t)).map (lineMap d j b c)
      convert hm using 1
      · funext x
        fin_cases x <;> simp [f,direction_line]
      · funext x
        fin_cases x; simp [f,direction_line]
  | triple a a' a'' t u =>
    have ha : ((a ≠ a' ∧ a ≠ a'') ∧ a' ≠ a'') ∧ t ≠ u := by simpa [Op.good] using h
    refine ⟨Fin 3,Fin 2,inferInstance,inferInstance,![f a,f a',f a''],![f t,f u],?_,?_,?_⟩
    · funext x
      simp only [census,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
      rfl
    · funext x
      simp only [census,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
      rfl
    · have hm := (moves_triple (hd a a' ha.1.1.1) (hd a a'' ha.1.1.2) (hd a' a'' ha.1.2)
        (hd t u ha.2)).map (lineMap d j b c)
      convert hm using 1
      · funext x
        fin_cases x <;> simp [f,direction_line]
      · funext x
        fin_cases x <;> simp [f,direction_line]

def tally (f : Step → Triple → ℕ) : List Step → Triple → ℕ
  | [] => 0
  | s :: l => f s + tally f l

theorem tally_realizes {d : Letter → Plane K} (hd : Six d)
    (l : List Step) (h : l.all (fun s => s.op.good)) :
    Realizes K (direction d) (tally Step.used l) (tally Step.made l) := by
  induction l with
  | nil => exact realizes_empty
  | cons s l ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    exact (step_realizes hd s h.1).parallel (ih h.2)

/-- Both availability and balance are checked before a stage is applied. -/
def stageOK (l : List Step) (p q : Triple → ℕ) : Prop :=
  l.all (fun s => s.op.good) ∧ ∀ a b c : Letter,
    tally Step.used l (a,b,c) ≤ p (a,b,c) ∧
    tally Step.made l (a,b,c) + (p (a,b,c) - tally Step.used l (a,b,c)) = q (a,b,c)

instance stageDec (l : List Step) (p q : Triple → ℕ) : Decidable (stageOK l p q) := by
  unfold stageOK
  infer_instance

theorem stage_realizes {d : Letter → Plane K} (hd : Six d) {l : List Step}
    {p q : Triple → ℕ} (h : stageOK l p q) : Realizes K (direction d) p q := by
  let r := p - tally Step.used l
  have hp : tally Step.used l + r = p := by
    funext ⟨a,b,c⟩
    exact Nat.add_sub_of_le (h.2 a b c).1
  have hq : tally Step.made l + r = q := by
    funext ⟨a,b,c⟩
    exact (h.2 a b c).2
  exact hp ▸ hq ▸ (tally_realizes hd l h.1).parallel (realizes_keep _ r)

end ATG.Projective
