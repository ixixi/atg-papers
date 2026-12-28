module

public import ATG.A.Comparison

/-! Folding an ordinary four-site direct sum with a sign on the first site. -/

@[expose] public section
noncomputable section
namespace ATG.A

def fourBlocks {I : Type} (X Y : Four I) : Four (I ⊕ I)
  | .inl a, .inl b, .inl c, .inl d => X a b c d
  | .inr a, .inr b, .inr c, .inr d => Y a b c d
  | _, _, _, _ => 0

def fourImage {I J : Type} [Fintype I] (a b c d : J → I → ℂ) (X : Four I) : Four J :=
  fun i j u v => ∑ x, a i x * ∑ y, b j y * ∑ z, c u z * ∑ w, d v w * X x y z w

def signedFold {I : Type} [DecidableEq I] (i : I) : I ⊕ I → ℂ :=
  Sum.elim (delta i) (fun j => -delta i j)

theorem fold_difference {I : Type} [Fintype I] [DecidableEq I] (X Y : Four I) :
    fourImage signedFold foldLeg foldLeg foldLeg (fourBlocks X Y) = X - Y := by
  funext i j u v
  simp [fourImage, signedFold, foldLeg, delta, fourBlocks, Fintype.sum_sum_type, ite_mul, sub_eq_add_neg]

/-- The four-site spectral laws, including invariance under invertible relabelling
and nonzero diagonal scaling. -/
def FourRules (Φ : RectangleValue) : Prop :=
  (∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
      (a b c d : J → I → ℂ) (X : Four I), Φ (fourImage a b c d X) ≤ Φ X) ∧
  (∀ {I : Type} [Fintype I] [DecidableEq I] (X Y : Four I),
    Φ (fourBlocks X Y) = Φ X + Φ Y) ∧
  (∀ {I : Type} [Fintype I] [DecidableEq I] (X : Four (I ⊕ I)),
    Φ (fun a b c d => X a b c.swap d.swap) = Φ X) ∧
  (∀ {I : Type} [Fintype I] [DecidableEq I] (a : I → ℂ), (∀ i, a i ≠ 0) →
    Φ (fourLeg (Matrix.diagonal a)) = (Fintype.card I : ℝ))

theorem rectangle_rules {Φ : RectangleValue} (hf : FourRules Φ) : RectangleRules Φ := by
  obtain ⟨hmon, hadd, hswap, hdiag⟩ := hf
  refine ⟨?_, ?_, hswap, hdiag⟩
  · intro I _ _ X Y
    rw [← fold_difference, ← hadd X Y]
    apply hmon
  · intro I _ _ X
    have he : fourSum X = fourBlocks X X := by
      funext a b c d
      cases a <;> cases b <;> cases c <;> cases d <;> rfl
    rw [he, hadd X X, two_mul]

end ATG.A
