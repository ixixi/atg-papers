module

public import ATG.A.Excess
public import ATG.Foundations.Wire

/-! Conditional comparison. The rectangle input and the compatibility
inequality are separate hypotheses, not consequences of the three
single-triangle laws. -/

@[expose] public section

noncomputable section
namespace ATG.A

open Matrix
open scoped Matrix

abbrev Four (I : Type) := I → I → I → I → ℂ

abbrev RectangleValue := ∀ {I : Type} [Fintype I] [DecidableEq I], Four I → ℝ

def RectangleRules (Φ : RectangleValue) : Prop :=
  (∀ {I : Type} [Fintype I] [DecidableEq I] (X Y : Four I), Φ (X - Y) ≤ Φ X + Φ Y) ∧
  (∀ {I : Type} [Fintype I] [DecidableEq I] (X : Four I), Φ (fourSum X) = 2 * Φ X) ∧
  (∀ {I : Type} [Fintype I] [DecidableEq I] (X : Four (I ⊕ I)),
    Φ (fun a b c d => X a b c.swap d.swap) = Φ X) ∧
  (∀ {I : Type} [Fintype I] [DecidableEq I] (a : I → ℂ), (∀ i, a i ≠ 0) →
    Φ (fourLeg (Matrix.diagonal a)) = (Fintype.card I : ℝ))

def PairingBound (f g : Evaluation) (Φ : RectangleValue) : Prop :=
  ∀ {I L : Type} [Fintype I] [Fintype L] [DecidableEq I] (M N : Matrix L I ℂ),
    0 < f (listTensor M) → 0 < g (listTensor N) →
      Φ (fourLeg (Mᵀ * N)) ≤
        (2 : ℝ) ^ ((bits (f (listTensor M)) + bits (g (listTensor N))) / width)

theorem twoBases_positive {f : Evaluation} (hm : MonotoneLocal f) (hw : WireLaw f)
    (k : ℕ) : 0 < f (listTensor (twoBases ℂ k)) := by
  refine lt_of_lt_of_le zero_lt_one (one_le_price hm hw ?_)
  intro h
  have he := congrFun (congrFun (congrFun h (Sum.inl 0)) (Sum.inl 0)) 0
  simp [listTensor, twoBases] at he

theorem gram_estimate {Φ : RectangleValue} (hΦ : RectangleRules Φ) (k : ℕ) :
    2 * Φ (fourLeg (walsh ℂ k)) ≤
      Φ (fourLeg ((twoBases ℂ k)ᵀ * twoBases ℂ k)) + 2 * (2 : ℝ) ^ k := by
  obtain ⟨hsub, hsum, hswap, hdiag⟩ := hΦ
  let T := fourLeg ((twoBases ℂ k)ᵀ * twoBases ℂ k)
  let D := fourLeg (diagonalPart ((2 : ℂ) ^ k) : Matrix (Word k ⊕ Word k) (Word k ⊕ Word k) ℂ)
  have hd : Φ D = 2 * (2 : ℝ) ^ k := by
    unfold D
    rw [diagonalPart_eq]
    refine Eq.trans (hdiag _ ?_) ?_
    · rintro (x | y) <;> simp
    · rw [Fintype.card_sum, card_word, ← two_mul]
      push_cast
      rfl
  have he : T - D = (fun a b c d => fourSum (fourLeg (walsh ℂ k)) a b c.swap d.swap) := by
    funext a b c d
    simp only [T, D, Pi.sub_apply, twoBases_gram, split_gram, add_sub_cancel_left]
  have h := hsub T D
  rw [he, hswap, hsum] at h
  rw [← hd]
  exact h

theorem twoBases_comparison {f g : Evaluation} {Φ : RectangleValue} {k : ℕ}
    (hk : 0 < k) (hf : MonotoneLocal f) (hwf : WireLaw f)
    (hg : MonotoneLocal g) (hwg : WireLaw g) (hdiag : TripleDiagonal g)
    (hΦ : RectangleRules Φ) (hp : PairingBound f g Φ)
    (hW : Φ (fourLeg (walsh ℂ k)) = (2 : ℝ) ^ (3 * (k : ℝ) / width)) :
    3 / 2 * (k : ℝ) + 1 + excess k ≤ bits (f (listTensor (twoBases ℂ k))) := by
  have hl := twoBases_positive hf hwf k
  have hr := twoBases_positive hg hwg k
  refine rectangle_scalar hk (twoBases_upper hg hdiag k hr) ?_
  rw [← hW]
  exact (gram_estimate hΦ k).trans (add_le_add_left (hp _ _ hl hr) _)

theorem twoBases64_comparison {f g : Evaluation} {Φ : RectangleValue}
    (hf : MonotoneLocal f) (hwf : WireLaw f)
    (hg : MonotoneLocal g) (hwg : WireLaw g) (hdiag : TripleDiagonal g)
    (hΦ : RectangleRules Φ) (hp : PairingBound f g Φ)
    (hW : Φ (fourLeg (walsh ℂ 64)) = (2 : ℝ) ^ (3 * (64 : ℝ) / width)) :
    97 + 0.18088 < bits (f (listTensor (twoBases ℂ 64))) := by
  have h := twoBases_comparison (k := 64) (by norm_num) hf hwf hg hwg hdiag hΦ hp
    (by simpa only [Nat.cast_ofNat] using hW)
  push_cast at h
  linarith [excess64_bound]

end ATG.A
