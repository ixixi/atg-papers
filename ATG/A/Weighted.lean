module

public import ATG.A.Power

/-! Wire exponents 1-b in (0,1) and their local consequences. -/

@[expose] public section
noncomputable section
namespace ATG.A

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] {b : ℝ} {f : Evaluation}

def Weighted (b : ℝ) (f : Evaluation) : Prop :=
  MonotoneLocal f ∧ AdditiveBlocks f ∧ Multiplicative f ∧
    ∀ (I : Type) [Fintype I] [DecidableEq I], f (wire I) = (Fintype.card I : ℝ) ^ (1-b)

theorem original_weight : Weighted (1/3) f ↔ LocalRules f ∧ Multiplicative f := by
  unfold Weighted LocalRules WireLaw
  rw [show (1:ℝ) - 1/3 = 2/3 by ring]
  tauto

theorem weighted_zero (hb' : b < 1) (hf : Weighted b f) : f (0 : Triple I J K) = 0 := by
  have h₁ := hf.1 (0 : I → Empty → ℂ) (0 : J → Empty → ℂ) (0 : K → Unit → ℂ) (wire Empty)
  have h₂ := hf.1 (0 : Empty → I → ℂ) (0 : Empty → J → ℂ) (0 : Unit → K → ℂ) (0 : Triple I J K)
  have hw : f (wire Empty) = 0 := by
    rw [show f (wire Empty) = (Fintype.card Empty : ℝ) ^ (1-b) from hf.2.2.2 Empty,Fintype.card_empty,Nat.cast_zero,Real.zero_rpow (by linarith)]
  dsimp only at h₁ h₂
  rw [show localImage (0 : Empty → I → ℂ) (0 : Empty → J → ℂ)
    (0 : Unit → K → ℂ) (0 : Triple I J K) = wire Empty from funext fun i => i.elim,hw] at h₂
  rw [show localImage (0 : I → Empty → ℂ) (0 : J → Empty → ℂ)
    (0 : K → Unit → ℂ) (wire Empty) = 0 by funext i j k; simp [localImage],hw] at h₁
  exact le_antisymm h₁ h₂

theorem weighted_pos (hf : Weighted b f) {X : Triple I J K} (hx : X ≠ 0) : 1 ≤ f X := by
  classical
  obtain ⟨i, j, k, h⟩ : ∃ i j k, X i j k ≠ 0 := by
    by_contra! h'
    exact hx (funext fun i => funext fun j => funext fun k => h' i j k)
  let a : Unit → I → ℂ := fun _ x => (X i j k)⁻¹ * delta i x
  let d : Unit → J → ℂ := fun _ => delta j
  let c : Unit → K → ℂ := fun _ => delta k
  have he : localImage a d c X = wire Unit := by
    funext u v w
    simp [localImage, a, d, c, wire, delta, ite_mul, mul_ite, h]
  have h' := hf.1 a d c X
  rw [he, hf.2.2.2] at h'
  simpa using h'

theorem weighted_nonneg (hb' : b < 1) (hf : Weighted b f) (X : Triple I J K) : 0 ≤ f X := by
  by_cases h : X = 0
  · rw [h, weighted_zero hb' hf]
  exact zero_le_one.trans (weighted_pos hf h)

theorem weighted_diag (hb' : b < 1) (hf : Weighted b f) : TripleDiagonal f := by
  have h : ∀ n : ℕ, ∀ (L : Type) [Fintype L] [DecidableEq L],
      Fintype.card L = n → f (listTensor (1 : Matrix L L ℂ)) = (n : ℝ) := by
    intro n
    induction n with
    | zero =>
      intro L _ _ hL
      have : IsEmpty L := Fintype.card_eq_zero_iff.mp hL
      rw [show listTensor (1 : Matrix L L ℂ) = 0 from funext fun i => isEmptyElim i,
        weighted_zero hb' hf, Nat.cast_zero]
    | succ n ih =>
      intro L _ _ hL
      let e : Fin n ⊕ Unit ≃ L := Fintype.equivOfCardEq (by simp [hL])
      have he := price_relabel hf.1 (listTensor (1 : Matrix L L ℂ))
        (blockSum (listTensor (1 : Matrix (Fin n) (Fin n) ℂ)) (wire Unit)) e e e (by
          rintro (x|x) (y|y) (z|z) <;>
            simp [blockSum, wire, delta, listTensor, Matrix.one_apply, e.injective.eq_iff])
      have hbl : f (blockSum (listTensor (1 : Matrix (Fin n) (Fin n) ℂ)) (wire Unit)) =
          f (listTensor (1 : Matrix (Fin n) (Fin n) ℂ)) + f (wire Unit) := hf.2.1 _ _
      have hw : f (wire Unit) = (Fintype.card Unit : ℝ) ^ (1-b) := hf.2.2.2 Unit
      rw [← he,hbl,hw,ih (Fin n) (Fintype.card_fin n)]
      simp
  intro L _ _
  exact h _ L rfl

theorem weighted_power (hf : Weighted b f)
    (a : ℕ) (X : Triple I J K) : f (coordinates a X) = (f X) ^ a := by
  induction a with
  | zero =>
    have he := price_relabel hf.1 (wire Unit) (coordinates 0 X)
      (Fintype.equivOfCardEq (by simp)) (Fintype.equivOfCardEq (by simp))
      (Fintype.equivOfCardEq (by simp)) (by intros; simp [wire, delta, coordinates])
    have hw : f (wire Unit) = (Fintype.card Unit : ℝ) ^ (1-b) := hf.2.2.2 Unit
    simp [he, hw]
  | succ n ih =>
    have he := price_relabel hf.1 (grouped X (coordinates n X)) (coordinates (n+1) X)
      (Fin.consEquiv _).symm (Fin.consEquiv _).symm (Fin.consEquiv _).symm (by
        intro i j k
        rw [coordinates, Fin.prod_univ_succ]
        rfl)
    have hm : f (grouped X (coordinates n X)) = f X * f (coordinates n X) := hf.2.2.1 _ _
    rw [he, hm, ih, pow_succ']

end ATG.A
