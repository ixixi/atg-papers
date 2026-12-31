module

public import ATG.Graphs.Split

/-! A finite rare-event inequality from splitting the second event
into an OR. A one-sided exponential bound suffices for the limit. -/

@[expose] public section
noncomputable section
namespace ATG.Graphs

open ATG.A ATG.Types Filter Topology Real Finset Equiv
open scoped Classical

variable {x y b a : ℝ} {f : Evaluation}

theorem or_bound (hf : Both f) (hx : 0 < x) (hx' : x < 1)
    (hb : 0 ≤ b) (hb' : b < 1) {n : ℕ} (hn : 0 < n) :
    threeGain f x ((1-x)*(1-(1-b)^n)) ≤
      (n:ℝ) * (alpha f * (x*b/(1-b))) := by
  have : NeZero n := ⟨hn.ne'⟩
  have h := or_gain (T:=Fin n) hf hx hx'.le hb hb'.le
  rw [Fintype.card_fin] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hu := sub_pos.mpr hx'
  have hv := sub_pos.mpr hb'
  have ht := mul_pos hu hv
  have hs : x+(1-x)*b < 1 := by linarith
  apply (three_upper hf hx.le (mul_nonneg hu.le hb) hs).trans_eq
  rw [show 1-x-(1-x)*b = (1-x)*(1-b) by ring]
  field_simp

theorem or_exponential (hf : Both f) (hx : 0 < x) (hx' : x < 1)
    (ha : 0 ≤ a) {n : ℕ} (hn : 0 < n) :
    threeGain f x ((1-x)*(1-exp (-a))) ≤
      alpha f * (x*a) * exp (a/(n:ℝ)) := by
  have hn' : 0 < (n:ℝ) := by positivity
  let b := 1-exp (-(a/(n:ℝ)))
  have hb : 0 ≤ b := sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
  have hb' : b < 1 := sub_lt_self _ (exp_pos _)
  have he : 1-b = exp (-(a/(n:ℝ))) := by unfold b; ring
  have hv : exp (-a) = (1-b)^n := by
    rw [he,← exp_nsmul,nsmul_eq_mul,mul_neg,mul_div_cancel₀ _ hn'.ne']
  have hu : b ≤ a/n := by unfold b; linarith only [add_one_le_exp (-(a/(n:ℝ)))]
  have hα := (alpha_bounds hf).1
  rw [hv]
  apply (or_bound hf hx hx' hb hb' hn).trans
  rw [he,exp_neg,div_inv_eq_mul]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu hx.le)
      (exp_pos _).le) hα) hn'.le).trans_eq
  field_simp

theorem or_logarithm (hf : Both f) (hx : 0 < x) (hy : 0 ≤ y) (hz : x+y < 1) :
    threeGain f x y ≤ alpha f * x * (-log (1-y/(1-x))) := by
  have hx' : x < 1 := by linarith
  have hw := sub_pos.mpr hx'
  have hv : 0 < 1-y/(1-x) := sub_pos.mpr ((div_lt_one hw).mpr (by linarith))
  let a := -log (1-y/(1-x))
  have ha : 0 ≤ a :=
    neg_nonneg.mpr (log_nonpos hv.le (sub_le_self _ (div_nonneg hy hw.le)))
  have he : (1-x)*(1-exp (-a)) = y := by
    unfold a
    rw [neg_neg,exp_log hv,sub_sub_cancel,mul_div_cancel₀ _ hw.ne']
  have ht := (tendsto_const_nhds (x:=a)).div_atTop
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hu := ht.rexp.const_mul (alpha f * (x*a))
  rw [exp_zero,mul_one,← mul_assoc] at hu
  apply ge_of_tendsto hu
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  simpa only [he,mul_assoc] using or_exponential hf hx hx' ha hn

theorem rare_information (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : x+y < 1) :
    x * (-log (1-y)) ≤ threeInfo x y := by
  have hx' : 0 < 1-x := by linarith
  have hz' : 0 < 1-x-y := by linarith
  have h₂ := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hx') hy
  have h₃ := mul_le_mul_of_nonneg_left
    (log_le_sub_one_of_pos (show 0 < 1+x*y/(1-x-y) by positivity)) hz'.le
  rw [add_sub_cancel_left,mul_div_cancel₀ _ hz'.ne'] at h₃
  rw [three_info_log hx hy hz]
  linarith

def rareBound (f : Evaluation) (x y : ℝ) :=
  -log (1-y)/2 + alpha f * log (1-y/(1-x))

theorem rare_deficit (hf : Both f) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : x+y < 1) :
    x * rareBound f x y ≤ threeDeficit f x y := by
  rcases hx.eq_or_lt with h|hx
  · rw [← h,zero_mul]
    exact deficit_nonneg hf _ _ (three_law le_rfl hy (by linarith))
  have hu := or_logarithm hf hx hy hz
  have hv := rare_information hx.le hy hz
  unfold threeGain gain at hu
  unfold threeInfo at hv
  unfold rareBound threeDeficit
  linarith


theorem rare_limit (f : Evaluation) (p : ℝ) (hy : y < 1) :
    Tendsto (fun u => rareBound f (u*p) y) (𝓝 (0:ℝ))
      (𝓝 (coefficient f * (-log (1-y)))) := by
  have ht := (tendsto_id (x:=𝓝 (0:ℝ))).mul_const p
  have h₁ := (tendsto_const_nhds (x:=(1:ℝ))).sub ht
  have h₂ := (tendsto_const_nhds (x:=y)).div h₁ (by simp)
  have h₃ := (tendsto_const_nhds (x:=(1:ℝ))).sub h₂
  have h₄ := h₃.log (by simpa using (sub_pos.mpr hy).ne')
  have h₅ := (tendsto_const_nhds (x:=-log (1-y)/2)).add (h₄.const_mul (alpha f))
  simp only [zero_mul,sub_zero,div_one,Pi.div_apply,id_eq] at h₅
  convert h₅ using 2
  · rfl
  unfold coefficient
  ring

end ATG.Graphs
