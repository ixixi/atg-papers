module

public import ATG.E.Clocked

/-! Arbitrary finite families of lines. A coordinate grid is the special case
in which each line inserts a letter into a word with one position left open. -/

@[expose] public section

namespace ATG.Projective
open Finset
noncomputable section

variable {K F : Type*} [Field K] [Field F] [LinearOrder F] [IsStrictOrderedRing F]
variable {X I : Type} [DecidableEq X] {A : I → Type} [∀ i, Fintype (A i)]
  [∀ i, DecidableEq (A i)]
variable {D : ∀ i, A i → Plane K} {E : ∀ i, A i → X}

def Directions (D : ∀ i, A i → Plane K) : Prop :=
  (∀ i a, D i a ≠ 0) ∧ ∀ i a b, a ≠ b → bracket (D i a) (D i b) ≠ 0

def scatter {L : Type} [Fintype L] (f : L → X) (s : Stock L) : Stock X :=
  fun x => ∑ a, if f a = x then s a else 0

inductive Simultaneous (E : ∀ i, A i → X) (D : ∀ i, A i → Plane K) :
    Stock X → Stock X → Prop
  | line (i : I) {s t} (h : Realizes K (D i) s t) :
      Simultaneous E D (scatter (E i) s) (scatter (E i) t)
  | thin {s t} (h : t ≤ s) : Simultaneous E D s t
  | sum {a b c d} (h : Simultaneous E D a b) (k : Simultaneous E D c d) :
      Simultaneous E D (a+c) (b+d)
  | trim {a b c} (h : Simultaneous E D a b) (k : c ≤ b) : Simultaneous E D a c

theorem parallel_lines (E : ∀ i, A i → X) (D : ∀ i, A i → Plane K) :
    ParallelRule (Simultaneous E D) :=
  ⟨.thin,.sum,.trim⟩

def Adjacent (E : ∀ i, A i → X) (U V : X → F) : Prop :=
  V ≤ U ∧ ∀ i, Sorts (U ∘ E i) (V ∘ E i)

variable [Fintype X]

theorem mass_scatter {L : Type} [Fintype L] (f : L → X) (s : Stock L) (U : X → F) :
    mass U (scatter f s) = mass (U ∘ f) s := by
  simp only [mass,scatter,Nat.cast_sum,mul_sum]
  rw [sum_comm]
  simp

omit [LinearOrder F] [IsStrictOrderedRing F] [DecidableEq X] in
theorem mass_add (U : X → F) (s t : Stock X) : mass U (s+t) = mass U s + mass U t := by
  simp [mass,mul_add,sum_add_distrib]

omit [DecidableEq X] in
theorem mass_mono {U V : X → F} (hv : 0 ≤ V) (h : V ≤ U)
    {s t : Stock X} (ht : t ≤ s) : mass V t ≤ mass U s := by
  exact sum_le_sum fun i _ =>
    mul_le_mul (h i) (Nat.cast_le.mpr (ht i)) (Nat.cast_nonneg _) ((hv i).trans (h i))

theorem stage_mono (hd : Directions D) {U V : X → F} (hv : 0 ≤ V) (h : Adjacent E U V)
    {s t} (a : Simultaneous E D s t) : mass V t ≤ mass U s := by
  induction a with
  | line i a =>
    rw [mass_scatter,mass_scatter]
    exact sorted_bound (hd.1 i) (hd.2 i) (fun j => h.1 (E i j)) (h.2 i) a
  | thin a => exact mass_mono hv h.1 a
  | sum _ _ ha hb => rw [mass_add,mass_add]; exact add_le_add ha hb
  | trim _ a ih => exact (mass_mono hv le_rfl a).trans ih

def movesAt {L : Type} [Fintype L] [DecidableEq L] (e : L → X) :
    Finset (Stock X × Stock X) :=
  (univ.filter (fun p : Finset L × Finset L => p.1.card = p.2.card + 1)).image
    (fun p => (scatter e (unitList p.1), scatter e (unitList p.2)))

variable [Fintype I]

def finiteMoves (E : ∀ i, A i → X) : Finset (Stock X × Stock X) :=
  (univ.image fun x : X => (Pi.single x 1,Pi.single x 1)) ∪ univ.biUnion (fun i => movesAt (E i))

theorem move_runs (hd : Directions D) (E : ∀ i, A i → X) :
    ∀ m ∈ finiteMoves E, Simultaneous E D m.1 m.2 := by
  intro m hm
  rcases mem_union.mp hm with h|h
  · obtain ⟨_,_,rfl⟩ := mem_image.mp h
    exact .thin le_rfl
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
  obtain ⟨_,hp,rfl⟩ := mem_image.mp hi
  exact .line i (interpolate_move (hd.2 i) (mem_filter.mp hp).2)

omit [DecidableEq X] in
theorem mass_cast (F : Type*) [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (w s : Stock X) : mass (fun x => (w x : F)) s = ↑(w ⬝ᵥ s) := by
  simp [mass,dotProduct]

omit [Fintype I] in
theorem lines_mass (hd : Directions D) {s t} (h : Simultaneous E D s t) :
    (1 : Stock X) ⬝ᵥ t ≤ (1 : Stock X) ⬝ᵥ s := by
  induction h with
  | line i a =>
    have he {L : Type} [Fintype L] (e : L → X) (x : Stock L) :
        (1 : Stock X) ⬝ᵥ scatter e x = ∑ j, x j := by
      simp only [dotProduct,Pi.one_apply,one_mul,scatter]
      rw [sum_comm]; simp
    rw [he,he]
    exact (alphabet_losses (hd.1 i) (hd.2 i) a).1
  | thin a => exact dotProduct_le_dotProduct_of_nonneg_left a (fun _ => Nat.zero_le _)
  | sum _ _ a b => rw [dotProduct_add,dotProduct_add]; exact Nat.add_le_add a b
  | trim _ a b =>
    exact (dotProduct_le_dotProduct_of_nonneg_left a (fun _ => Nat.zero_le _)).trans b

theorem moves_mass (hd : Directions D) (E : ∀ i, A i → X) : Supports (finiteMoves E) 1 :=
  fun m hm => lines_mass hd (move_runs hd E m hm)

theorem prices_adjacent (F : Type*) [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {u v : Stock X} (h : CoversPrice (finiteMoves E) u v) :
    Adjacent E (fun x => (u x : F)) (fun x => (v x : F)) := by
  have hv : (fun x => (v x : F)) ≤ (fun x => (u x : F)) := by
    intro x
    have hh := h _ (mem_union_left _ (mem_image_of_mem _ (mem_univ x)))
    simpa [dotProduct_single] using (Nat.cast_le (α := F)).mpr hh
  refine ⟨hv,fun i C B hc => ?_⟩
  let P := (bothEnds C,noEnds C)
  have hp : P ∈ univ.filter (fun p : Finset (A i) × Finset (A i) =>
      p.1.card = p.2.card + 1) := mem_filter.mpr ⟨mem_univ _,endpoint_count hc.1⟩
  have hy := h _ (mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,mem_image_of_mem _ hp⟩))
  have hy' := (Nat.cast_le (α := F)).mpr hy
  simp only [← mass_cast,mass_scatter,P] at hy'
  have he := (endpoint_cost (U := (fun x => (u x : F)) ∘ E i)
    (V := (fun x => (v x : F)) ∘ E i) (fun a => hv (E i a)) hc).1
  exact sub_nonneg.mp (he.symm ▸ sub_nonneg.mpr hy')

end
end ATG.Projective
