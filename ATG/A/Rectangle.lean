module

public import ATG.A.Gram
public import ATG.A.PriceGap

/-! The comparison of two triangle prices, conditional on the rectangle
input. The two evaluations need not be related by a symmetry. -/

@[expose] public section
noncomputable section

namespace ATG.A

def width : ℝ := 1 + Real.sqrt 3

theorem width_bounds : 0 < width ∧ width < 3 := by
  unfold width
  constructor
  · positivity
  · have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
    nlinarith

def ratio (k : ℕ) : ℝ := (2 : ℝ) ^ ((k : ℝ) - 3 * k / width)

def excess (k : ℕ) : ℝ := width - 5 / 2 + width * Real.logb 2 (1 - ratio k)

theorem ratio_bounds {k : ℕ} (hk : 0 < k) : 0 < ratio k ∧ ratio k < 1 := by
  obtain ⟨hd, h₃⟩ := width_bounds
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  unfold ratio
  refine ⟨by positivity, Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) ?_⟩
  rw [sub_neg, lt_div_iff₀ hd]
  nlinarith

theorem rectangle_scalar {k : ℕ} (hk : 0 < k) {l r : ℝ}
    (hr : r ≤ 3 / 2 * ((k : ℝ) + 1))
    (h : 2 * (2 : ℝ) ^ (3 * (k : ℝ) / width) ≤
      2 ^ ((l + r) / width) + 2 * (2 : ℝ) ^ k) :
    3 / 2 * (k : ℝ) + 1 + excess k ≤ l := by
  have hd := width_bounds.1
  have hp := sub_pos.mpr (ratio_bounds hk).2
  have ht : 0 < (2 : ℝ) ^ (3 * (k : ℝ) / width) := by positivity
  have hh : 2 * (2 : ℝ) ^ (3 * (k : ℝ) / width) * (1 - ratio k) ≤
      (2 : ℝ) ^ ((l + r) / width) := by
    have he : (2 : ℝ) ^ (3 * (k : ℝ) / width) * ratio k = (2 : ℝ) ^ k := by
      unfold ratio
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_sub_cancel, Real.rpow_natCast]
    rw [mul_sub, mul_one, mul_assoc 2 _ (ratio k), he]
    linarith
  have hl := (Real.logb_le_iff_le_rpow (by norm_num : 1 < (2 : ℝ)) (by positivity)).mpr hh
  rw [Real.logb_mul (by positivity) hp.ne', Real.logb_mul (by norm_num) ht.ne',
      Real.logb_self_eq_one (by norm_num), Real.logb_rpow (by norm_num) (by norm_num),
      le_div_iff₀ hd, add_mul, add_mul, div_mul_cancel₀ _ hd.ne'] at hl
  unfold excess
  linarith

def TripleDiagonal (f : Evaluation) : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I],
    f (listTensor (1 : Matrix I I ℂ)) = (Fintype.card I : ℝ)

theorem diagonal_image {I L : Type} [Fintype I] [DecidableEq I]
    (U : Matrix L I ℂ) :
    localImage delta delta (fun z i => U z i) (listTensor (1 : Matrix I I ℂ)) =
      listTensor U := by
  funext x y z
  by_cases h : x = y <;> simp [listTensor, localImage, delta, ite_mul, mul_ite, Matrix.one_apply, h]

theorem list_price_bound {f : Evaluation} (hm : MonotoneLocal f) (hd : TripleDiagonal f)
    {I L : Type} [Fintype I] [Fintype L] [DecidableEq I] (U : Matrix L I ℂ) :
    f (listTensor U) ≤ (Fintype.card I : ℝ) := by
  rw [← diagonal_image U, ← hd I]
  exact hm _ _ _ _

theorem twoBases_upper {f : Evaluation} (hm : MonotoneLocal f) (hd : TripleDiagonal f)
    (k : ℕ) (hp : 0 < f (listTensor (twoBases ℂ k))) :
    bits (f (listTensor (twoBases ℂ k))) ≤ 3 / 2 * ((k : ℝ) + 1) := by
  have h := list_price_bound hm hd (twoBases ℂ k)
  rw [Fintype.card_sum, card_word, ← two_mul] at h
  push_cast at h
  have hh := Real.logb_le_logb_of_le (by norm_num : 1 < (2 : ℝ)) hp h
  rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_pow, Real.logb_self_eq_one
    (by norm_num)] at hh
  unfold bits
  linarith

end ATG.A
