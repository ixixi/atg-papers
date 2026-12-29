module

public import ATG.Graphs.ProductCycle
public import ATG.Graphs.Limit
public import ATG.Graphs.Slope

/-! Every two-row price contributes a lower bound to the cycle limit. -/

@[expose] public section
noncomputable section
namespace ATG.Graphs

open ATG.A ATG.Types Filter Topology Real Finset Equiv
open scoped Classical

variable {m n : ℕ} [NeZero m] {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {f : Evaluation}

theorem binary_cost (hf : System f) (hm : n < m) (X : Matrix (ZMod 2) I ℂ)
    (hx : 0 < f (listTensor X)) :
    (n:ℝ) * (log 2 * (bits (f (listTensor X)) - logb 2 (Fintype.card I) - 1/2)
      - cycleGain (middle f) m - discrepancy f (bitStep m)) ≤
      3/2 * Fintype.card I * log m := by
  obtain ⟨ξ,hξ⟩ := chart hf.1.1 X
  obtain ⟨a,ha⟩ := slope_bound hf.1.1 hf.1.2.1 hm ξ (hx.trans_le hξ)
  have hh : bits (f (listTensor X)) ≤ bits (f (listTensor (slope ξ))) := by
    unfold bits
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact logb_le_logb_of_le (by norm_num : (1:ℝ)<2) hx hξ
  have hl : 0 < log 2 := log_pos (by norm_num)
  have he := mul_le_mul_of_nonneg_left (orbit_cover hf.1.1 hf.1.2.1 (bitStep m) a)
    (Nat.cast_nonneg (α:=ℝ) n)
  have h := mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) n)
  have hu : log 2 * logb 2 m = log m := by rw [logb,mul_div_cancel₀ _ hl.ne']
  rw [cycleGain,cycleFee_eq,discrepancy,stepFee]
  linear_combination log 2 * ha + log 2 * he + log 2 * h +
    (3/2*Fintype.card I-(n:ℝ)) * hu

theorem binary_limit (hf : System f) {g : ℝ}
    (hg : Tendsto (cycleGain (middle f)) atTop (𝓝 g)) (X : Matrix (ZMod 2) I ℂ)
    (hx : 0 < f (listTensor X)) :
    log 2 * (bits (f (listTensor X)) - logb 2 (Fintype.card I) - 1/2) ≤ g := by
  by_contra! hh
  let δ := (log 2 * (bits (f (listTensor X)) - logb 2 (Fintype.card I) - 1/2) - g)/3
  have hδ : 0 < δ := by unfold δ; linarith
  have hl : Tendsto (fun n : ℕ => log n / (n:ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hu := hl.const_mul (3*(Fintype.card I:ℝ))
  rw [mul_zero] at hu
  obtain ⟨M,hM⟩ := eventually_atTop.1 ((eventually_ge_atTop 2).and
    ((hg.eventually (gt_mem_nhds (by linarith : g < g+δ))).and (hu.eventually (gt_mem_nhds hδ))))
  obtain ⟨m,_,hm,hd⟩ := discrepancy_small hf M (hM M le_rfl).1 δ hδ
  obtain ⟨hm',hg',hu'⟩ := hM m hm
  have hm'' : (2:ℝ) ≤ m := by exact_mod_cast hm'
  rw [← mul_div_assoc] at hu'
  have hv := (div_lt_iff₀ (by linarith : 0 < (m:ℝ))).mp hu'
  have hc := binary_cost hf (n:=m-1) (m:=m) (by omega) X hx
  rw [Nat.cast_sub (by omega),Nat.cast_one] at hc
  have hge : 2*δ < log 2 * (bits (f (listTensor X)) - logb 2 (Fintype.card I) - 1/2)
      - cycleGain (middle f) m := by unfold δ at *; linarith
  have ht := mul_lt_mul_of_pos_left (by linarith only [hd,hge] : δ <
      log 2 * (bits (f (listTensor X)) - logb 2 (Fintype.card I) - 1/2)
      - cycleGain (middle f) m - discrepancy f (bitStep m)) (by linarith : 0 < (m:ℝ)-1)
  linarith only [ht,hc,hv,mul_le_mul_of_nonneg_right hm'' hδ.le]

end ATG.Graphs
