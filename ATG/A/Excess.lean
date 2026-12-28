module

public import ATG.A.Rectangle
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! Certified binary logarithmic excess at dimension 2^64. -/

@[expose] public section
noncomputable section
namespace ATG.A

theorem width_interval : 2.7320508 < width ∧ width < 2.73205081 := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have hp := Real.sqrt_nonneg 3
  unfold width
  constructor <;> nlinarith

theorem ratio64_le : ratio 64 ≤ 0.012897 := by
  have hd := width_bounds.1
  have he := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 0.1919 by norm_num) 5
  have hl : 0.27686 ≤ 192 / width - 70 := by
    rw [le_sub_iff_add_le, le_div_iff₀ hd]
    linarith [width_interval.2]
  have hb : 0.1919 ≤ Real.log 2 * (192 / width - 70) := by
    have h := mul_le_mul Real.log_two_gt_d9.le hl (by norm_num) (Real.log_pos (by norm_num)).le
    linarith
  have hp := he.trans (Real.exp_le_exp.mpr hb)
  norm_num [Finset.sum_range_succ, Nat.factorial] at hp
  unfold ratio
  norm_num
  rw [show (64 : ℝ) - 192 / width = -(192 / width - 70 + ↑(6 : ℕ)) by push_cast; ring,
    Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), inv_le_iff_one_le_mul₀ (by positivity),
    Real.rpow_add_natCast (by norm_num : (2 : ℝ) ≠ 0),
    Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

theorem log_ratio64 : -0.012981 ≤ Real.log (1 - ratio 64) := by
  have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 0.012981 by norm_num) 4
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  have hp := sub_pos.mpr (ratio_bounds (show 0 < 64 by norm_num)).2
  rw [Real.le_log_iff_exp_le hp, Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  have hh : 1 ≤ 0.987103 * Real.exp 0.012981 := by linarith
  exact hh.trans (mul_le_mul_of_nonneg_right (by linarith [ratio64_le]) (Real.exp_pos _).le)

theorem excess64_bound : 0.18088 < excess 64 := by
  have hl : -0.018728 < Real.logb 2 (1 - ratio 64) := by
    rw [Real.logb, lt_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
    linarith [Real.log_two_gt_d9, log_ratio64]
  have h := mul_lt_mul_of_pos_left hl width_bounds.1
  unfold excess
  linarith [width_interval.1]

end ATG.A
