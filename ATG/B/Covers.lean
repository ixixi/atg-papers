module

public import ATG.B.Scaling
public import ATG.B.Achieve
import Mathlib.Algebra.Group.Fin.Basic

/-! Edge clique covers of complements of paths and cycles. -/
@[expose] public section
noncomputable section
namespace ATG.B.Covers

open Finset Crown Scale
open scoped Classical

variable {N n m t : ℕ} {c : Bool}

def Near (c : Bool) (N i j : ℕ) : Prop :=
  i+1=j ∨ j+1=i ∨ c=true ∧ ((i=0 ∧ j+1=N) ∨ (j=0 ∧ i+1=N))

def Cover (c : Bool) (N t : ℕ) : Prop :=
  ∃ f : Fin N → Finset (Fin t), ∀ i j, i ≠ j →
    (Disjoint (f i) (f j) ↔ Near c N i j)

def Cliques (c : Bool) (N t : ℕ) : Prop :=
  ∃ K : Fin t → Finset (Fin N), ∀ i j, i ≠ j →
    ((∃ k, i ∈ K k ∧ j ∈ K k) ↔ ¬ Near c N i j)

def cc (c : Bool) (N : ℕ) := sInf {t | Cover c N t}

/-- The same incidence matrix can be read by vertices or by clique coordinates.
Only distinct pairs are tested, for an arbitrary relation on finite vertices. -/
theorem transpose_of_relation {V : Type*} [Fintype V] (adj : V → V → Prop) (t : ℕ) :
    (∃ f : V → Finset (Fin t), ∀ i j, i ≠ j → (Disjoint (f i) (f j) ↔ adj i j)) ↔
    (∃ K : Fin t → Finset V, ∀ i j, i ≠ j → ((∃ k, i ∈ K k ∧ j ∈ K k) ↔ ¬ adj i j)) := by
  constructor
  · rintro ⟨f,h⟩
    refine ⟨fun k => univ.filter fun i => k ∈ f i,?_⟩
    intro i j he
    simp [← h i j he,not_disjoint_iff]
  · rintro ⟨f,h⟩
    refine ⟨fun i => univ.filter fun k => i ∈ f k,?_⟩
    intro i j he
    apply not_iff_not.mp
    simpa [not_disjoint_iff] using h i j he

theorem transpose : Cover c N t ↔ Cliques c N t :=
  transpose_of_relation (fun i j : Fin N => Near c N i j) t

theorem cross [NeZero n] (hn : 3 ≤ n) (i j : Fin n) :
    Near true (2*n) (2*i.val) (2*j.val+1) ↔ i=j ∨ i=j+1 := by
  cases n with
  | zero => omega
  | succ n =>
    have := Fin.val_last n
    simp only [Near,Fin.ext_iff,Fin.val_add_one,true_and]
    split
    · omega
    · omega

theorem extract [NeZero n] (hn : 3 ≤ n) (P : Law) (h : Cover true (2*n) t) :
    t ∈ sizes P n := by
  obtain ⟨f,h⟩ := h
  rw [possible hn]
  refine ⟨fun i => f ⟨2*i,by omega⟩,fun j => (f ⟨2*j+1,by omega⟩)ᶜ,?_⟩
  intro i j
  rw [←cross hn,← h (⟨2*i,by omega⟩) (⟨2*j+1,by omega⟩) (by
    intro he; have := congrArg Fin.val he; simp at this; omega),disjoint_left,subset_iff]
  simp

theorem even [NeZero n] (hn : 3 ≤ n) {S T : Fin n → Finset (Fin t)}
    (h : Inc S T) : Cover true (2*n) (t+2) := by
  let f := (Fintype.equivFinOfCardEq (α:=Fin t ⊕ Bool)
    (by simp : Fintype.card (Fin t ⊕ Bool) = t+2)).toEmbedding
  let A := fun i => ((S i).disjSum {false}).map f
  let B := fun j => ((T j)ᶜ.disjSum {true}).map f
  let p := fun i : Fin (2*n) => (⟨i.val/2,by omega⟩ : Fin n)
  let X := fun i : Fin (2*n) => if i.val%2=0 then A (p i) else B (p i)
  have ab (i j) : Disjoint (A i) (B j) ↔ Near true (2*n) (2*i.val) (2*j.val+1) := by
    unfold A B
    rw [disjoint_map,cross hn,←h i j,disjoint_left,subset_iff]
    constructor
    · intro h' a ha
      by_contra h''
      exact h' (a:=.inl a) (by simp [ha]) (by simp [h''])
    · rintro h' (a|a) ha hb
      · exact (mem_compl.mp (inl_mem_disjSum.mp hb)) (h' (inl_mem_disjSum.mp ha))
      · simp at ha hb
        grind
  refine ⟨X,?_⟩
  intro i j _
  have pi : (p i).val = i.val/2 := rfl
  have pj : (p j).val = j.val/2 := rfl
  unfold X
  split_ifs
  · unfold A Near
    rw [disjoint_map,disjoint_left]
    have hh : ¬∀ ⦃a⦄, a ∈ (S (p i)).disjSum {false} → a ∉ (S (p j)).disjSum {false} :=
      fun e => e (a:=.inr false) (by simp) (by simp)
    exact iff_of_false hh (by omega)
  · rw [ab,show 2*(p i).val=i by omega,show 2*(p j).val+1=j by omega]
  · rw [disjoint_comm,ab,show 2*(p i).val+1=i by omega,show 2*(p j).val=j by omega]
    unfold Near; tauto
  · unfold B Near
    rw [disjoint_map,disjoint_left]
    have hh : ¬∀ ⦃a⦄, a ∈ (T (p i))ᶜ.disjSum {true} → a ∉ (T (p j))ᶜ.disjSum {true} :=
      fun e => e (a:=.inr true) (by simp) (by simp)
    exact iff_of_false hh (by omega)

theorem compare (hn : 3 ≤ n) (P : Law) :
    minimum P n ≤ cc true (2*n) ∧ cc true (2*n) ≤ minimum P n + 2 := by
  have : NeZero n := ⟨by omega⟩
  have ex : n ∈ sizes P n := by
    rw [possible hn]
    exact ⟨fun i => {i},fun j => {j,j+1},fun i j => by simp⟩
  obtain ⟨S,T,h⟩ := (possible hn P).mp (Nat.sInf_mem ⟨_,ex⟩ : minimum P n ∈ sizes P n)
  have hx := even hn h
  have hv : Cover true (2*n) (cc true (2*n)) :=  @Nat.sInf_mem {t | Cover true (2*n) t} ⟨_,hx⟩
  exact ⟨Nat.sInf_le (extract hn P hv),Nat.sInf_le hx⟩

end ATG.B.Covers
