module

public import ATG.A.Walsh

/-! Bilinear contraction at the shared leg and the off-diagonal direct sum. -/

@[expose] public section

noncomputable section

namespace ATG.A

open Matrix
open scoped Matrix

variable {I L : Type} {K : Type*} [Field K]

def listTensor [DecidableEq I] (U : Matrix L I K) (x x' : I) (z : L) :=
  if x = x' then U z x else 0

theorem contract_lists [DecidableEq I] [Fintype L] (U V : Matrix L I K)
    (x x' y y' : I) :
    ∑ z, listTensor U x x' z * listTensor V y y' z =
      fourLeg (Uᵀ * V) x x' y y' := by
  by_cases hx : x = x' <;> by_cases hy : y = y' <;>
    simp [listTensor, fourLeg, hx, hy, Matrix.mul_apply]

def fourSum (F : I → I → I → I → K) :
    (I ⊕ I) → (I ⊕ I) → (I ⊕ I) → (I ⊕ I) → K
  | .inl a, .inl b, .inl c, .inl d => F a b c d
  | .inr a, .inr b, .inr c, .inr d => F a b c d
  | _, _, _, _ => 0

def diagonalPart [DecidableEq I] (a : K) : Matrix (I ⊕ I) (I ⊕ I) K :=
  Matrix.fromBlocks 1 0 0 (a • (1 : Matrix I I K))

theorem diagonalPart_eq [DecidableEq I] (a : K) :
    (diagonalPart a : Matrix (I ⊕ I) (I ⊕ I) K) =
      Matrix.diagonal (Sum.elim (fun _ => 1) (fun _ => a)) := by
  ext (x|x) (y|y) <;> simp [diagonalPart, Matrix.diagonal_apply, Matrix.one_apply, mul_ite]

theorem split_gram [DecidableEq I] (M : Matrix I I K) (a : K) (x x' y y' : I ⊕ I) :
    fourLeg (Matrix.fromBlocks 1 M M (a • (1 : Matrix I I K))) x x' y y' =
    fourLeg (diagonalPart a) x x' y y' + fourSum (fourLeg M) x x' y.swap y'.swap := by
  cases x <;> cases x' <;> cases y <;> cases y' <;>
    simp [fourLeg, diagonalPart, fourSum]

theorem contract_twoBases [CharZero K] {k : ℕ} (x x' y y' : Word k ⊕ Word k) :
    ∑ z, listTensor (twoBases K k) x x' z * listTensor (twoBases K k) y y' z =
    fourLeg (diagonalPart ((2 : K) ^ k)) x x' y y' +
      fourSum (fourLeg (walsh K k)) x x' y.swap y'.swap := by
  rw [contract_lists, twoBases_gram, split_gram]

end ATG.A
