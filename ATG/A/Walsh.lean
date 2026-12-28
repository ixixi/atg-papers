module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! The two-basis matrix and the four-leg character tensor over a field
of characteristic zero. This module makes no price assumption. -/

@[expose] public section
noncomputable section

namespace ATG.A

open Matrix
open scoped Matrix

abbrev Word (k : ℕ) := Fin k → ZMod 2

variable {k : ℕ}

theorem card_word (k : ℕ) : Fintype.card (Word k) = 2 ^ k := by
  simp [Word, ZMod.card]

theorem word_cancel (x y : Word k) : x + y = 0 ↔ x = y := by
  rw [eq_neg_iff_add_eq_zero.symm]
  have hn : -y = y := funext fun i => ZMod.neg_eq_self_mod_two (y i)
  rw [hn]

def walsh (K : Type*) [Field K] (k : ℕ) : Matrix (Word k) (Word k) K :=
  Matrix.of fun x y => if (∑ i, x i * y i) = 0 then 1 else -1

variable (K : Type*) [Field K]

theorem walsh_comm (x y : Word k) : walsh K k x y = walsh K k y x := by
  simp [walsh, mul_comm]

theorem walsh_transpose (k : ℕ) : (walsh K k)ᵀ = walsh K k := by
  ext x y
  exact walsh_comm K y x

theorem walsh_add (x y z : Word k) :
    walsh K k (x + y) z = walsh K k x z * walsh K k y z := by
  simp only [walsh, Matrix.of_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  have h : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases h (∑ i, x i * z i) with hx | hx <;>
    rcases h (∑ i, y i * z i) with hy | hy <;>
    simp [hx, hy, CharTwo.add_self_eq_zero]

theorem walsh_shift {x : Word k} (hx : x ≠ 0) :
    ∃ u : Word k, ∀ y, walsh K k x (y + u) = -walsh K k x y := by
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  let u : Word k := Pi.single i 1
  have hu : walsh K k u x = -1 := by
    simp [walsh, u, Pi.single_apply, ite_mul, hi]
  refine ⟨u, fun y => ?_⟩
  rw [walsh_comm, walsh_add, hu, walsh_comm, mul_neg_one]

variable [CharZero K]

theorem walsh_sum (x : Word k) :
    ∑ y, walsh K k x y = if x = 0 then (2 : K) ^ k else 0 := by
  by_cases hx : x = 0
  · subst x
    simp [walsh]
  obtain ⟨u, hu⟩ := walsh_shift K hx
  have h : -(∑ y, walsh K k x y) = ∑ y, walsh K k x y := by
    rw [← Finset.sum_neg_distrib]
    exact Fintype.sum_equiv (Equiv.addRight u) _ _ (fun y => (hu y).symm)
  rw [ite_eq_right hx]
  exact neg_eq_self.mp h

theorem walsh_square (k : ℕ) : walsh K k * walsh K k = (2 : K) ^ k • (1 : Matrix (Word k) (Word k) K) := by
  ext x y
  rw [Matrix.mul_apply]
  have h (z : Word k) : walsh K k x z * walsh K k z y = walsh K k (x + y) z := by
    rw [walsh_add, walsh_comm K z y]
  simp_rw [h, walsh_sum, word_cancel]
  simp [Matrix.one_apply, mul_ite]

theorem walsh_inverse (k : ℕ) :
    ((2 : K) ^ k)⁻¹ • walsh K k * walsh K k = 1 ∧
    walsh K k * (((2 : K) ^ k)⁻¹ • walsh K k) = 1 := by
  simp [walsh_square]

def twoBases (K : Type*) [Field K] (k : ℕ) :
    Matrix (Word k) (Word k ⊕ Word k) K := Matrix.fromCols 1 (walsh K k)

theorem twoBases_gram (k : ℕ) :
    (twoBases K k)ᵀ * twoBases K k =
      Matrix.fromBlocks 1 (walsh K k) (walsh K k) ((2 : K) ^ k • (1 : Matrix (Word k) (Word k) K)) := by
  simp [twoBases, Matrix.transpose_fromCols,
    walsh_transpose, walsh_square]

theorem twoBases_cast (k : ℕ) :
    (twoBases ℚ k).map (Rat.castHom K) = twoBases K k := by
  ext x j
  cases j <;> simp [twoBases, walsh, Matrix.one_apply] <;> split <;> simp

def fourLeg {I : Type} [DecidableEq I] {F : Type*} [Zero F] (M : Matrix I I F) :
    I → I → I → I → F :=
  fun x x' y y' => if x = x' ∧ y = y' then M x y else 0

def binaryCode (k : ℕ) : AddSubgroup (Word k × Word k × Word k × Word k) where
  carrier := {p | p.1 = p.2.1 ∧ p.1 + p.2.2.1 = p.2.2.2}
  zero_mem' := by simp
  add_mem' := by
    intro p q hp hq
    exact ⟨congrArg₂ (· + ·) hp.1 hq.1,
      (add_add_add_comm p.1 q.1 p.2.2.1 q.2.2.1).trans (congrArg₂ (· + ·) hp.2 hq.2)⟩
  neg_mem' := by
    intro p hp
    exact ⟨congrArg Neg.neg hp.1, (neg_add _ _).symm.trans (congrArg Neg.neg hp.2)⟩

theorem binaryCode_mem (x x' z w : Word k) :
    (x,x',z,w) ∈ binaryCode k ↔ x = x' ∧ x + z = w := Iff.rfl

open scoped Classical in
theorem transform_fourLeg (x x' z w : Word k) :
    ∑ y, ∑ y', walsh K k z y * walsh K k w y' * fourLeg (walsh K k) x x' y y' =
      if (x,x',z,w) ∈ binaryCode k then (2 : K) ^ k else 0 := by
  simp only [binaryCode_mem]
  by_cases hx : x = x'
  · subst x'
    simp only [fourLeg, true_and, mul_ite, mul_zero, Fintype.sum_ite_eq]
    have h (y) : walsh K k z y * walsh K k w y * walsh K k x y =
        walsh K k (x + z + w) y := by
      rw [walsh_add, walsh_add]
      ring
    simp_rw [h, walsh_sum, word_cancel]
  · simp [fourLeg, hx]

end ATG.A
