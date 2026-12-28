module

public import ATG.A.Walsh
public import Mathlib.LinearAlgebra.Matrix.Rank

/-! The seven bipartitions of the four-leg Walsh tensor. -/

@[expose] public section

noncomputable section

namespace ATG.A

open Matrix

variable (K : Type*) [Field K] (k : ℕ)

theorem walsh_rank [CharZero K] : (walsh K k).rank = 2 ^ k := by
  have h := Matrix.rank_mul_le_right (((2 : K) ^ k)⁻¹ • walsh K k) (walsh K k)
  rw [(walsh_inverse K k).1, Matrix.rank_one, card_word] at h
  exact h.antisymm' (by simpa only [card_word] using (walsh K k).rank_le_card_height)

def leftCut (K : Type*) [Field K] (k : ℕ) :
    Matrix (Word k) (Word k × Word k × Word k) K :=
  Matrix.of fun x p => fourLeg (walsh K k) x p.1 p.2.1 p.2.2

theorem leftCut_rank : (leftCut K k).rank = 2 ^ k := by
  apply le_antisymm
  · simpa only [card_word] using (leftCut K k).rank_le_card_height
  have h := (leftCut K k).rank_submatrix_le id (fun x => (x,0,0))
  have he : (leftCut K k).submatrix id (fun x => (x,0,0)) = 1 := by
    ext x y
    simp [leftCut, fourLeg, walsh, Matrix.one_apply]
  rwa [he, Matrix.rank_one, card_word] at h

theorem singleton_symmetries (x x' y y' : Word k) :
    fourLeg (walsh K k) x x' y y' = fourLeg (walsh K k) x' x y y' ∧
    fourLeg (walsh K k) x x' y y' = fourLeg (walsh K k) x x' y' y ∧
    fourLeg (walsh K k) x x' y y' = fourLeg (walsh K k) y y' x x' := by
  by_cases hx : x = x' <;> by_cases hy : y = y'
  · subst x'; subst y'; simp [fourLeg, walsh_comm K x y]
  · simp [fourLeg, hy, Ne.symm hy]
  · simp [fourLeg, hx, Ne.symm hx]
  · simp [fourLeg, hx, hy]

def verticalCut (K : Type*) [Field K] (k : ℕ) :
    Matrix (Word k × Word k) (Word k × Word k) K :=
  Matrix.of fun p q => fourLeg (walsh K k) p.1 p.2 q.1 q.2

theorem verticalCut_rank [CharZero K] : (verticalCut K k).rank = 2 ^ k := by
  apply le_antisymm
  · let A : Matrix (Word k × Word k) (Word k) K :=
      Matrix.of fun p u => if p.1 = u then (if p.1 = p.2 then 1 else 0) else 0
    let B : Matrix (Word k) (Word k × Word k) K :=
      Matrix.of fun u q => if q.1 = q.2 then walsh K k u q.1 else 0
    have he : verticalCut K k = A * B := by
      ext p q
      by_cases h : p.1 = p.2 <;> simp [verticalCut, Matrix.mul_apply, A, B, fourLeg, h, ite_mul]
    rw [he]
    refine (Matrix.rank_mul_le_right _ _).trans ?_
    simpa only [card_word] using B.rank_le_card_height
  · have h := (verticalCut K k).rank_submatrix_le (fun x => (x,x)) (fun y => (y,y))
    have he : (verticalCut K k).submatrix (fun x => (x,x)) (fun y => (y,y)) = walsh K k := by
      ext x y
      simp [verticalCut, fourLeg]
    rwa [he, walsh_rank] at h

def crossCut (K : Type*) [Field K] (k : ℕ) :
    Matrix (Word k × Word k) (Word k × Word k) K :=
  Matrix.of fun p q => fourLeg (walsh K k) p.1 q.1 p.2 q.2

theorem crossCut_diagonal :
    crossCut K k = Matrix.diagonal (fun p => walsh K k p.1 p.2) := by
  ext ⟨x,y⟩ ⟨z,w⟩
  simp [crossCut, fourLeg, Matrix.diagonal_apply]

theorem crossCut_rank : (crossCut K k).rank = (2 ^ k) ^ 2 := by
  classical
  have h (p : Word k × Word k) : walsh K k p.1 p.2 ≠ 0 := by
    unfold walsh
    rw [Matrix.of_apply]
    split <;> simp
  rw [crossCut_diagonal, Matrix.rank_diagonal]
  simp [h, sq]

/-- Order the other three legs with the partner of the isolated leg first. -/
def singleCut (K : Type*) [Field K] (k : ℕ) :
    Bool → Bool → Matrix (Word k) (Word k × Word k × Word k) K
  | false, false => leftCut K k
  | false, true => Matrix.of fun x p => fourLeg (walsh K k) p.1 x p.2.1 p.2.2
  | true, false => Matrix.of fun x p => fourLeg (walsh K k) p.2.1 p.2.2 x p.1
  | true, true => Matrix.of fun x p => fourLeg (walsh K k) p.2.1 p.2.2 p.1 x

theorem singleCut_rank (side digit : Bool) : (singleCut K k side digit).rank = 2 ^ k := by
  have h : singleCut K k side digit = leftCut K k := by
    ext x ⟨u,v,w⟩
    have hs := singleton_symmetries K k x u v w
    cases side <;> cases digit
    · rfl
    · exact hs.1.symm
    · exact hs.2.2.symm
    · exact ((singleton_symmetries K k v w u x).2.1).trans hs.2.2.symm
  rw [h, leftCut_rank]

def otherCrossCut (K : Type*) [Field K] (k : ℕ) :
    Matrix (Word k × Word k) (Word k × Word k) K :=
  Matrix.of fun p q => fourLeg (walsh K k) p.1 q.1 q.2 p.2

theorem otherCrossCut_rank : (otherCrossCut K k).rank = (2 ^ k) ^ 2 := by
  have h : otherCrossCut K k = crossCut K k := by
    ext ⟨x,y⟩ ⟨z,w⟩
    exact (singleton_symmetries K k x z w y).2.1
  rw [h, crossCut_rank]

end ATG.A
