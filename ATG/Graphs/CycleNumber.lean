module

public import ATG.Graphs.BinaryLimit
public import ATG.Graphs.Sharp

/-! Explicit numerical consequences at length 8192. -/

@[expose] public section
noncomputable section
namespace ATG.Graphs

open ATG.A ATG.Types Filter Topology Real Finset Equiv
open scoped Classical

variable {f : Evaluation}

theorem harmonic_limit (hf : System f) {g : ℝ}
    (hg : Tendsto (cycleGain (middle f)) atTop (𝓝 g)) :
    log 2 * 0.00282625 < g := by
  have h := binary_limit hf hg harmonic (harmonic_positive hf.1.1)
  have hc : (Fintype.card (Bool × ZMod 2):ℝ) = 2^2 := by
    simp only [Fintype.card_prod,Fintype.card_bool,ZMod.card]
    norm_num
  rw [hc,logb_pow,logb_self_eq_one (by norm_num : (1:ℝ) < 2),Nat.cast_ofNat] at h
  apply lt_of_lt_of_le _ h
  exact mul_lt_mul_of_pos_left (by linarith [harmonic_gap hf.1]) (by linarith [log_two_gt_d9])

theorem cycle_number (hf : System f) :
    log 2 * 0.00256 < cycleGain (middle f) 4096 ∧
    0.00176 < cycleGain (middle f) 4096 := by
  obtain ⟨g,hg,he⟩ := cycle_limit hf.2
  have h := (abs_le.mp (he 4096 (by norm_num))).1
  have h' := opening_bound (m:=4096) (by norm_num)
  norm_num only [Nat.cast_ofNat] at h'
  constructor <;> linarith only [log_two_gt_d9,harmonic_limit hf hg,h,h']

theorem cycle_alpha (hf : System f) (m : ℕ) (hm : 2 ≤ m) :
    cycleGain (middle f) m ≤ alpha (middle f) * (log m - log 2) := by
  have : NeZero m := ⟨by omega⟩
  obtain ⟨h,h'⟩ := cycle_flat hf.2 hm
  rw [← h,← h']
  exact gain_bound hf.2 _ _ flat_law

theorem alpha_number (hf : System f) : 1/4300 < alpha (middle f) := by
  have h := cycle_alpha hf 4096 (by norm_num)
  have he : (4096:ℕ) = 2^12 := by norm_num
  have h' : log ((4096:ℕ):ℝ) = 12 * log 2 := by
    rw [he,Nat.cast_pow,log_pow]
    norm_num
  rw [h'] at h
  apply lt_of_mul_lt_mul_right _ (by linarith [log_two_gt_d9] : 0 ≤ log 2)
  linarith only [h,(cycle_number hf).1,log_two_gt_d9]

end ATG.Graphs
