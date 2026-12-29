module

public import ATG.Graphs.Arc

/-! A system-independent error bound for the limit of the cycle excess. -/

@[expose] public section
noncomputable section
namespace ATG.Graphs

open ATG.A ATG.Types Filter Topology Real Finset Equiv
open scoped Classical

variable {m N q : ℕ} {f : Evaluation}

def opening (m : ℕ) : ℝ := 3/2 * log ((m:ℝ)*2/(m*2-1))

theorem opening_bound (hm : 2 ≤ m) : opening m ≤ 3/2 / ((m:ℝ)*2-1) := by
  have he : 2 ≤ (m:ℝ) := by exact_mod_cast hm
  have hn : 0 < (m:ℝ)*2-1 := by linarith
  have ht := log_le_sub_one_of_pos (by positivity : 0 < (m:ℝ)*2/(m*2-1))
  apply le_trans (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 3/2))
  rw [div_sub_one hn.ne',mul_div_assoc',sub_sub_cancel]
  exact le_of_eq (by ring)

theorem opening_limit : Tendsto opening atTop (𝓝 0) := by
  have hm := (tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_mul_const (by norm_num : (0:ℝ)<2)
  have hx : Tendsto (fun n : ℕ => (n:ℝ)*2 - 1) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [hm.eventually (eventually_ge_atTop (b+1))] with n hn
    linarith
  have ht := (tendsto_const_nhds (x:=(3/2:ℝ))).div_atTop hx
  apply squeeze_zero' _ _ ht
  · filter_upwards [eventually_ge_atTop 2] with m hm
    have he : 2 ≤ (m:ℝ) := by exact_mod_cast hm
    exact mul_nonneg (by norm_num) (log_nonneg ((one_le_div (by linarith :
      (0:ℝ)<m*2-1)).mpr (by linarith)))
  filter_upwards [eventually_ge_atTop 2] with m hm
  exact opening_bound hm

theorem cycle_upper (hf : Both f) (hm : 2 ≤ m) (h : m ≤ N) :
    cycleGain f N ≤ cycleGain f m + opening m := by
  have : NeZero m := ⟨by omega⟩
  have : NeZero N := ⟨by omega⟩
  have hN : 0 < N := by omega
  have ht := arc_slice hf hm h
  have hu := arc_pack (m:=m) (N:=m) (q:=1) hf (by simp)
  have he : 2 ≤ (m:ℝ) := by exact_mod_cast hm
  have hn : 0 < (m:ℝ)*2-1 := by linarith
  simp only [Nat.cast_one,log_one,mul_zero,add_zero] at hu
  rw [cycleGain,cycleGain,opening,log_div (by positivity) hn.ne',log_mul (by positivity)
    (by positivity)]
  rw [log_mul (by positivity) (by positivity)] at ht
  linarith only [ht,hu]

theorem cycle_lower (hf : Both f) (hm : 2 ≤ m) (h : m ≤ N) :
    cycleGain f m - opening m - 3/2 / ((N/m:ℕ):ℝ) ≤ cycleGain f N := by
  let q := N/m
  have hq : 0 < q := Nat.div_pos h (by omega)
  have : NeZero m := ⟨by omega⟩
  have : NeZero N := ⟨by omega⟩
  have hN : 0 < N := by omega
  have : NeZero q := ⟨hq.ne'⟩
  have ht := arc_slice hf hm le_rfl
  have hu := arc_pack (m:=m) (N:=N) (q:=q) hf (Nat.div_mul_le_self N m)
  have he : 2 ≤ (m:ℝ) := by exact_mod_cast hm
  have hn : 0 < (m:ℝ)*2-1 := by linarith
  have hq' : (N:ℝ) < q*(m:ℝ)+m := by
    exact_mod_cast (show N < q*m+m by
      rw [show q=N/m from rfl,Nat.mul_comm _ m]
      have := Nat.mod_add_div N m
      have := Nat.mod_lt N (by omega : 0<m)
      omega)
  have ha : (N:ℝ)/(q*m) - 1 ≤ 1/q := by
    field_simp
    linarith
  have hb := (log_le_sub_one_of_pos (by positivity : 0 < (N:ℝ)/(q*m))).trans ha
  rw [log_div (by positivity) (by positivity),log_mul (by positivity) (by positivity)] at hb
  rw [cycleGain,cycleGain,opening,log_div (by positivity) hn.ne']
  rw [show 3/2 / ((N/m:ℕ):ℝ) = 3/2*(1/q) by ring]
  linarith only [ht,hu,hb]

end ATG.Graphs
