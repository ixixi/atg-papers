module

public import Mathlib.Logic.Relation

/-! Bipartite connected components and the missing corner of a rectangle. -/

@[expose] public section

namespace ATG.B

variable {I J : Type*}

/-- Symmetric adjacency on the disjoint union of the vertex classes. -/
def Adj (G : I → J → Prop) : I ⊕ J → I ⊕ J → Prop
  | .inl i, .inr j => G i j
  | .inr j, .inl i => G i j
  | _, _ => False

/-- Every pair of opposite vertices in the same component is adjacent.
Isolated vertices are allowed. -/
def CompleteComponents (G : I → J → Prop) : Prop :=
  ∀ i j, Relation.ReflTransGen (Adj G) (.inl i) (.inr j) → G i j

/-- Order of the three edges: centre, left leaf, right leaf. -/
structure Corner (G : I → J → Prop) where
  i : I
  k : I
  j : J
  l : J
  centre : G i j
  left : G k j
  right : G i l
  missing : ¬ G k l

variable {G : I → J → Prop}

theorem Corner.distinct (c : Corner G) : c.i ≠ c.k ∧ c.j ≠ c.l := by
  constructor
  · exact fun h => c.missing (h ▸ c.right)
  · exact fun h => c.missing (h ▸ c.left)

/-- The three edges already give a walk between the two non-neighbours. -/
theorem Corner.not_complete (c : Corner G) : ¬ CompleteComponents G := by
  intro h
  exact c.missing (h c.k c.l
    (.tail (.tail (.tail .refl (show Adj G (.inl c.k) (.inr c.j) from c.left))
      (show Adj G (.inr c.j) (.inl c.i) from c.centre)) c.right))

/-- Propagate the neighbourhood of the initial vertex along an arbitrary walk. -/
theorem complete_of_rectangles
    (h : ∀ i k j l, G i j → G k j → G i l → G k l) : CompleteComponents G := by
  intro k l hw
  let good : I ⊕ J → Prop := Sum.elim (fun i => ∀ j, G i j → G k j) (G k)
  change good (.inr l)
  generalize Sum.inr l = v at hw ⊢
  induction hw with
  | refl => exact fun _ he => he
  | @tail x y _ ha ih =>
    cases x <;> cases y
    · exact False.elim ha
    · exact ih _ ha
    · exact fun j he => h _ k _ j ha ih he
    · exact False.elim ha

/-- A bipartite graph has a noncomplete component exactly when it contains
an induced three-edge path. No finiteness or support condition is needed. -/
theorem not_complete_iff_corner :
    ¬ CompleteComponents G ↔ Nonempty (Corner G) := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro hn
    apply h
    apply complete_of_rectangles
    intro i k j l hij hkj hil
    apply Classical.byContradiction
    intro hkl
    exact hn ⟨⟨i, k, j, l, hij, hkj, hil, hkl⟩⟩
  · rintro ⟨c⟩
    exact c.not_complete

end ATG.B
