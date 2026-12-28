module

public import ATG.A.Bridge

/-! Wire exponents 1-b in (0,1). We retain the normalization c = 3/2
only as a unit conversion in the copying theorem. -/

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

theorem weighted_copy (h : SpectralCopying) (hb : 0 < b) (hb' : b < 1) (hf : Weighted b f)
    {q : ℕ} (hq : 0 < q) (X : Triple (I × Fin q) (J × Fin q) K)
    (hl : ∀ i j k, X i j k ≠ 0 → i.2 = j.2) :
    f (markCopy X) ≤ f X * (q : ℝ) ^ b := by
  by_cases hx : X = 0
  · have hz : markCopy X = 0 := by subst X; funext i j k; simp [markCopy]
    rw [hz,hx,weighted_zero hb' hf,weighted_zero hb' hf,zero_mul]
  obtain ⟨a,d,z,δ,hs,had,hall,hc⟩ := h f hf.1 hf.2.1 hf.2.2.1 (weighted_zero hb' hf)
    (fun _ hX => weighted_pos hf hX) (weighted_diag hb' hf)
  rw [show f (wire (Fin 2)) = (Fintype.card (Fin 2) : ℝ) ^ (1-b) from hf.2.2.2 (Fin 2), Fintype.card_fin, Nat.cast_ofNat, bits,
    Real.logb_rpow_eq_mul_logb_of_pos (by norm_num),Real.logb_self_eq_one (by norm_num)] at had
  rw [show f (listTensor (1 : Matrix (Fin 2) (Fin 2) ℂ)) = (Fintype.card (Fin 2) : ℝ) from weighted_diag hb' hf (Fin 2), Fintype.card_fin, Nat.cast_ofNat,bits,
    Real.logb_self_eq_one (by norm_num)] at hall
  have h₁ : a ≠ d := by
    rintro rfl
    simp [hs] at had
    linarith
  have h₂ : z ≠ a := by
    rintro rfl
    rw [show ({z,d,z} : Finset (Fin 3)) = {z,d} by ext; simp; tauto] at hall
    linarith
  have h₃ : z ≠ d := by
    rintro rfl
    rw [show ({a,z,z} : Finset (Fin 3)) = {a,z} by simp] at hall
    linarith
  have hw := hc h₁ h₂ h₃ hq X hx hl
  rw [hall,had] at hw
  have hx' : 0 < f X := zero_lt_one.trans_le (weighted_pos hf hx)
  have hy : 0 < f (markCopy X) := zero_lt_one.trans_le (weighted_pos hf (markCopy_ne_zero hx))
  rw [← Real.logb_le_logb (by norm_num : (1:ℝ) < 2) hy (by positivity),
    Real.logb_mul hx'.ne' (by positivity),Real.logb_rpow_eq_mul_logb_of_pos (by positivity)]
  unfold bits at hw
  linarith

/-- Euclidean geometry, Lemma 2.1, specialized to continuous one-parameter
families. Zero arrays are included by normalization. -/
def SpectralClosure : Prop :=
  ∀ f : Evaluation, MonotoneLocal f → AdditiveBlocks f → Multiplicative f →
    (∀ {I J K : Type} [Fintype I] [Fintype J] [Fintype K],
      f (0 : Triple I J K) = 0) →
    (∀ {I J K : Type} [Fintype I] [Fintype J] [Fintype K],
      ∀ X : Triple I J K, X ≠ 0 → 1 ≤ f X) →
    TripleDiagonal f →
    ∀ {I J K : Type} [Fintype I] [Fintype J] [Fintype K] (F : ℂ → Triple I J K)
      (u : ℝ), 0 ≤ u → Continuous F → (∀ z, z ≠ 0 → f (F z) ≤ u) → f (F 0) ≤ u

end ATG.A
