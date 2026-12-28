module

public import ATG.B.Fold

/-! The traversal lemma stated on the full ground set, including all run markers. -/
@[expose] public section
noncomputable section
namespace ATG.B.Dense
open Finset

theorem path_bound {d k h : ℕ} {g : ℕ → ℕ → ℝ} (hg : Recurs h g)
    (hk : k+2*(d/h) ≤ d) :
    ∃ (U : Finset (ℕ ⊕ M)) (n : ℕ) (A : ℕ → Finset (ℕ ⊕ M)),
      #U = d+24 ∧ g d k ≤ n ∧
      (∀ i < n, A i ⊆ U ∧ #(A i) = k+1) ∧
      (∀ i < n, ∀ j < n, A i = A j → i = j) ∧
      ∀ i, i+1 < n → #(A i ∪ A (i+1)) = k+2 ∧
      ∀ j < n, A j ⊆ A i ∪ A (i+1) ↔ j=i ∨ j=i+1 := by
  obtain ⟨B,test,_,hb,hf⟩ := traversal hg (range d) true
  obtain ⟨_,P,_,_,_,hp,n,hn,f,v,w⟩ := hf k (by simpa [hb])
  rw [card_range] at hn
  let A := fun i => mark (v i) (f i)
  have inj (i) (hi : i < n) (j) (hj : j < n) (e : A i = A j) : i = j := by
    simp only [A,mark,disjSum_inj,singleton_inj] at e
    exact w.inj _ hi _ hj e.2 e.1
  refine ⟨(range d).disjSum univ,n,A,by simp [M],hn,?_,inj,?_⟩
  · intro i hi
    exact ⟨disjSum_mono (hp _ _ (w.atPt i hi).2).1 (subset_univ _),
      by simp [A,mark,(w.atPt i hi).1]⟩
  · intro i hi
    refine ⟨(path w hi w.pos).1,?_⟩
    intro j hj
    constructor
    · intro h
      exact ((path w hi hj).2 h).imp (inj _ hj _ (by omega)) (inj _ hj _ hi)
    · rintro (rfl|rfl)
      · exact subset_union_left
      · exact subset_union_right

end ATG.B.Dense
