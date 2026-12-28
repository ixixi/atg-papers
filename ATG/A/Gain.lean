module

public import ATG.A.Power

/-! Quantitative gap at the new dimensions. The multiplication is paid only
on the expensive side. -/

@[expose] public section
noncomputable section
namespace ATG.A

def draws (a : ℕ) := 1 + ⌈((a : ℝ) + 4) / 3⌉₊

def gain (a : ℕ) := 0.18088 * (a : ℝ) - 3 / 2 - Real.logb 2 (draws a)

theorem draws_one : draws 1 = 3 := by
  have h : ⌈(((1:ℕ):ℝ) + 4) / 3⌉₊ = 2 := (Nat.ceil_eq_iff (by decide)).mpr (by norm_num)
  unfold draws
  rw [h]

theorem single_copy_shortfall {k : ℕ} (hk : 0 < k) :
    excess k < 0.233 ∧ 0.233 < 3 + Real.logb 2 (draws 1) := by
  have hn := Real.logb_nonpos (by norm_num : (1:ℝ) < 2)
    (sub_pos.mpr (ratio_bounds hk).2).le (sub_le_self 1 (ratio_bounds hk).1.le)
  unfold excess
  rw [draws_one]
  constructor
  · linarith [mul_nonpos_of_nonneg_of_nonpos width_bounds.1.le hn, width_interval.2]
  · push_cast
    linarith [Real.logb_nonneg (by norm_num : (1:ℝ) < 2) (by norm_num : (1:ℝ) ≤ 3)]

theorem draws_bound (a : ℕ) : (draws a:ℝ) ≤ (a + 9:ℝ) / 3 := by
  have h : (3:ℝ) * draws a < (a:ℝ) + 10 := by
    unfold draws
    push_cast
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ ((a:ℝ) + 4) / 3)]
  have h' : 3 * draws a < a + 10 := by exact_mod_cast h
  have he : (3:ℝ) * draws a ≤ (a:ℝ) + 9 := by exact_mod_cast (by omega : 3 * draws a ≤ a + 9)
  linarith

theorem gain_center (a : ℕ) (ha : 39 ≤ a) :
    1.55432 + (0.18088 - 1/33) * ((a:ℝ)-39) ≤ gain a ∧
    1.55 + 0.15 * ((a:ℝ)-39) < 1.55432 + (0.18088 - 1/33) * ((a:ℝ)-39) := by
  have hd : 0 < (draws a:ℝ) := by unfold draws; positivity
  have hn : (39:ℝ) ≤ a := by exact_mod_cast ha
  have hb : Real.logb 2 ((draws a:ℝ) / 16) ≤ ((a:ℝ) - 39) / 33 := by
    rw [Real.logb, div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))]
    have hw : (33:ℝ) / 48 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < (draws a:ℝ) / 16),
      draws_bound a,mul_le_mul_of_nonneg_left hw (sub_nonneg.mpr hn)]
  rw [Real.logb_div hd.ne' (by norm_num), show (16:ℝ) = 2 ^ (4:ℕ) by norm_num,
    Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at hb
  push_cast at hb
  unfold gain
  constructor <;> linarith

theorem gain_bound (a : ℕ) (ha : 39 ≤ a) : 0.15 * (a:ℝ) - 4.3 < gain a := by
  obtain ⟨h,h'⟩ := gain_center a ha
  linarith

theorem gain_unbounded (K : ℝ) : ∃ a₀ : ℕ, ∀ a : ℕ, a₀ ≤ a →
    3 / 2 < gain a ∧ K < jump (gain a) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (100 * (|K| + 8))
  refine ⟨n, fun a ha => ?_⟩
  have hx : 100 * (|K| + 8) < (a : ℝ) := hn.trans_le (by exact_mod_cast ha)
  have h39 : 39 ≤ a := by
    have : (39:ℝ) ≤ a := by linarith [abs_nonneg K]
    exact_mod_cast this
  have hg : 3 / 2 < gain a := by linarith [gain_bound a h39, abs_nonneg K]
  exact ⟨hg, by linarith [gain_bound a h39, jump_lower hg.le, le_abs_self K, abs_nonneg K]⟩

theorem draws64 : draws 64 = 24 := by
  have h : ⌈(((64:ℕ):ℝ) + 4) / 3⌉₊ = 23 := (Nat.ceil_eq_iff (by decide)).mpr (by norm_num)
  unfold draws
  rw [h]

set_option exponentiation.threshold 512 in
theorem gain64 : 5.49 < gain 64 := by
  have h := Real.logb_lt_logb (by norm_num : (1:ℝ) < 2)
    (by positivity : (0:ℝ) < 3 ^ (200:ℕ)) (show (3:ℝ) ^ (200:ℕ) < 2 ^ (317:ℕ) by exact_mod_cast (by decide : (3:ℕ) ^ 200 < 2 ^ 317))
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at h
  unfold gain
  rw [draws64]
  push_cast at h ⊢
  rw [show (24:ℝ) = 3 * 2 ^ (3:ℕ) by norm_num, Real.logb_mul (by norm_num) (by positivity),
    Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
  push_cast
  linarith

theorem jump64 : 5 < jump (gain 64) := by
  have h₁ := Real.logb_lt_logb (by norm_num : (1:ℝ) < 2)
    (by positivity : (0:ℝ) < 2 ^ (10:ℕ)) (by norm_num : (2:ℝ) ^ (10:ℕ) < 11 ^ (3:ℕ))
  have h₂ := Real.logb_lt_logb (by norm_num : (1:ℝ) < 2)
    (by positivity : (0:ℝ) < 12 ^ (5:ℕ)) (by norm_num : (12:ℝ) ^ (5:ℕ) < 2 ^ (18:ℕ))
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at h₁ h₂
  push_cast at h₁ h₂
  have hv : (12:ℝ) < 2 ^ (gain 64 / (3 / 2)) :=
    (Real.logb_lt_iff_lt_rpow (by norm_num) (by norm_num)).mp (by linarith [gain64])
  have h₃ := Real.logb_lt_logb (by norm_num : (1:ℝ) < 2)
    (by norm_num : (0:ℝ) < 11) (by linarith : (11:ℝ) < 2 ^ (gain 64 / (3 / 2)) - 1)
  unfold jump bits
  linarith

end ATG.A
