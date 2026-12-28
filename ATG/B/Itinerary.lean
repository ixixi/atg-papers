module

public import ATG.B.Portals

/-! Interleave visits with three-run transitions in any order. -/
@[expose] public section
noncomputable section
namespace ATG.B.Dense

open Finset
open scoped Classical

abbrev Slot := Fin 4 × F

def areas (G : Slot → Region) (f : Slot → Prop) : Region :=
  fun m x => ∃ j, f j ∧ G j m x

def Sorted (k : ℕ) (G : Slot → Region) : Prop :=
  ∀ a b m x y, G a m x → G b m y → #x = k → x ⊆ y → a = b

variable {G : Slot → Region} {k : ℕ} {l r : ℝ} {U X Y Z A D : F}
    {f g h : Slot → Prop}

theorem union_paths (hs : Sorted k G)
    (u : Piece k l (areas G f) X Y) (v : Piece k r (areas G g) Y Z)
    (hd : ∀ j, f j → g j → False) (hu : ∀ j, f j ∨ g j → h j) :
    Piece k (l+r) (areas G h) X Z := by
  apply glue u v
  · rintro m x y ⟨a,ha,ha'⟩ ⟨b,hb,hb'⟩ hx he
    exact hd b (hs _ _ _ _ _ ha' hb' hx he ▸ ha) hb
  · rintro m x y ⟨a,ha,ha'⟩ ⟨b,hb,hb'⟩ hx he
    exact hd b hb (hs _ _ _ _ _ ha' hb' hx he ▸ ha)
  · rintro m x (⟨a,ha,ha'⟩|⟨a,ha,ha'⟩)
    · exact ⟨a,hu a (.inl ha),ha'⟩
    · exact ⟨a,hu a (.inr ha),ha'⟩

theorem unit_path (j : Slot) (w : Piece k l (G j) X Y) :
    Piece k l (areas G (· = j)) X Y :=
  mono w le_rfl (fun _ _ h => ⟨j,rfl,h⟩)

def link (A D : F) (j : Slot) : Prop := j = (0,A) ∨ j = (1,A) ∨ j = (2,D)

theorem connect (hs : Sorted k G)
    (u : Piece k 0 (G (0,A)) X Y) (v : Piece k 0 (G (1,A)) Y Z)
    (w : Piece k 0 (G (2,D)) Z U) : Piece k 0 (areas G (link A D)) X U := by
  have h := union_paths (h := fun j => j = (0,A) ∨ j = (1,A))
    hs (unit_path _ u) (unit_path _ v) (by simp) (fun _ h => h)
  simpa using union_paths (h := link A D) hs h (unit_path _ w)
    (by simp) (by simp [link]; grind)

def used (I : Finset F) (A D : F) (j : Slot) : Prop :=
  j.2 ∈ I ∨ link A D j

theorem tour (hs : Sorted k G) (V : F → Prop) (H : F → F) (cost : F → ℝ)
    (travel : ∀ A D, V A → V D → Piece k 0 (areas G (link A D)) (H A) (H D))
    (I : Finset F) (good : ∀ j ∈ I, V j ∧ Piece k (cost j) (G (3,j)) (H j) (H j))
    (a : V A) (d : V D) (ha : A ∉ I) (hd : D ∉ I) :
    Piece k (∑ j ∈ I, cost j) (areas G (used I A D)) (H A) (H D) := by
  induction I using Finset.induction_on generalizing A with
  | empty => simpa [show used ∅ A D = link A D by ext; simp [used]] using travel A D a d
  | @insert j I hj ih =>
    obtain ⟨va,u⟩ := good j (mem_insert_self _ _)
    simp only [mem_insert,not_or] at ha hd
    have v := ih (A := j) (fun x h => good x (mem_insert_of_mem h)) va hj hd.2
    have w := union_paths (h := fun x => link A j x ∨ x=(3,j)) hs
      (travel A j a va) (unit_path _ u) (by simp [link]) (fun _ h => h)
    rw [sum_insert hj,← zero_add (cost j)]
    refine union_paths hs w v ?_ ?_
    · simp only [used,link]
      rintro x ((rfl|rfl|rfl)|rfl) <;> simp [ha.2,hj,ha.1,Ne.symm hd.1]
    · simp [link,used]
      grind

end ATG.B.Dense
