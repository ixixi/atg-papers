module

public import ATG.A.LowPrice
public import ATG.A.Comparison

/-! Consequences of the three local rules, including diagonal normalization. -/

@[expose] public section
noncomputable section

namespace ATG.A

variable {I J K I' J' K' : Type} [Fintype I] [Fintype J] [Fintype K]
  [Fintype I'] [Fintype J'] [Fintype K'] {f : Evaluation}

def LocalRules (f : Evaluation) : Prop := MonotoneLocal f ∧ AdditiveBlocks f ∧ WireLaw f

theorem zero_price (hm : MonotoneLocal f) (hw : WireLaw f) :
    f (0 : Triple I J K) = 0 := by
  apply le_antisymm (zero_price_le hm hw)
  have h := hm (0 : Empty → I → ℂ) (0 : Empty → J → ℂ) (0 : Unit → K → ℂ)
    (0 : Triple I J K)
  rw [show localImage (0 : Empty → I → ℂ) (0 : Empty → J → ℂ)
    (0 : Unit → K → ℂ) (0 : Triple I J K) = wire Empty from funext fun i => i.elim, hw] at h
  simpa [Real.zero_rpow (by norm_num : (2 : ℝ) / 3 ≠ 0)] using h

theorem wire_bits [DecidableEq I] [Nonempty I] (hw : WireLaw f) :
    bits (f (wire I)) = Real.logb 2 (Fintype.card I) := by
  have h := Fintype.card_pos (α := I)
  have hu : f (wire I) = (Fintype.card I : ℝ) ^ (2 / 3 : ℝ) := hw I
  rw [bits, hu, Real.logb_rpow_eq_mul_logb_of_pos (by positivity)]
  ring

theorem price_relabel (hm : MonotoneLocal f) (X : Triple I J K) (Y : Triple I' J' K')
    (a : I' ≃ I) (b : J' ≃ J) (c : K' ≃ K)
    (he : ∀ i j k, Y i j k = X (a i) (b j) (c k)) : f Y = f X := by
  classical
  have h₁ : localImage (fun i => delta (a i)) (fun j => delta (b j))
      (fun k => delta (c k)) X = Y := by
    funext i j k
    simp [localImage, delta, ite_mul, he]
  have h₂ : localImage (fun i => delta (a.symm i)) (fun j => delta (b.symm j))
      (fun k => delta (c.symm k)) Y = X := by
    funext i j k
    simp [localImage, delta, ite_mul, he]
  exact le_antisymm (h₁ ▸ hm _ _ _ X) (h₂ ▸ hm _ _ _ Y)

theorem triple_diagonal (hf : LocalRules f) : TripleDiagonal f := by
  have h : ∀ n : ℕ, ∀ (L : Type) [Fintype L] [DecidableEq L],
      Fintype.card L = n → f (listTensor (1 : Matrix L L ℂ)) = (n : ℝ) := by
    intro n
    induction n with
    | zero =>
      intro L _ _ hL
      have : IsEmpty L := Fintype.card_eq_zero_iff.mp hL
      rw [show listTensor (1 : Matrix L L ℂ) = 0 from funext fun i => isEmptyElim i,
        zero_price hf.1 hf.2.2, Nat.cast_zero]
    | succ n ih =>
      intro L _ _ hL
      let e : Fin n ⊕ Unit ≃ L := Fintype.equivOfCardEq (by simp [hL])
      have he := price_relabel hf.1 (listTensor (1 : Matrix L L ℂ))
        (blockSum (listTensor (1 : Matrix (Fin n) (Fin n) ℂ)) (wire Unit)) e e e (by
          rintro (x|x) (y|y) (z|z) <;>
            simp [blockSum, wire, delta, listTensor, Matrix.one_apply, e.injective.eq_iff])
      have hb : f (blockSum (listTensor (1 : Matrix (Fin n) (Fin n) ℂ)) (wire Unit)) =
          f (listTensor (1 : Matrix (Fin n) (Fin n) ℂ)) + f (wire Unit) := hf.2.1 _ _
      have hw : f (wire Unit) = (Fintype.card Unit : ℝ) ^ (2 / 3 : ℝ) := hf.2.2 Unit
      rw [← he, hb, hw, ih (Fin n) (Fintype.card_fin n)]
      simp
  intro L _ _
  exact h _ L rfl

def grouped (X : Triple I J K) (Y : Triple I' J' K') :
    Triple (I × I') (J × J') (K × K') :=
  fun i j k => X i.1 j.1 k.1 * Y i.2 j.2 k.2

def Multiplicative (f : Evaluation) : Prop :=
  ∀ {A B C D E F : Type} [Fintype A] [Fintype B] [Fintype C]
      [Fintype D] [Fintype E] [Fintype F] (X : Triple A B C) (Y : Triple D E F),
      f (grouped X Y) = f X * f Y

theorem exact_support {r m R : ℕ} {D : Slot r m R → Set ℚ}
    {s : Fin m → Finset (Fin R)} {S : Matrix (Fin R) (Fin m) ℚ}
    (hS : ∀ i j, i ∈ s j → S i j ∈ D (.inr (i, j)))
    (hz : ∀ i j, i ∉ s j → S i j = 0)
    (hn : ∀ i j, i ∈ s j → 0 ∉ D (.inr (i, j))) (i j) :
    S i j ≠ 0 ↔ i ∈ s j := by
  constructor
  · exact fun h => by_contra fun hi => h (hz i j hi)
  · exact fun hi h => hn i j hi (h ▸ hS i j hi)

end ATG.A
