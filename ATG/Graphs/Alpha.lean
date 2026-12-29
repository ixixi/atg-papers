module

public import ATG.Graphs.Perspective

/-! The limiting three-edge coefficient. No nondegeneracy assumption
on the complementary coefficient is made. -/

@[expose] public section
noncomputable section
namespace ATG.Graphs

open ATG.A ATG.Types Filter Topology Real Finset Equiv
open scoped Classical

variable {x y s t u v : ℝ} {f : Evaluation}

def ratios (f : Evaluation) : Set ℝ := {a | ∃ s t, 0 < s ∧ 0 < t ∧ pathRatio f s t = a}

def alpha (f : Evaluation) := sSup (ratios f)

def coefficient (f : Evaluation) := 1/2 - alpha f

theorem ratios_nonempty (f : Evaluation) : (ratios f).Nonempty :=
  ⟨_,1,1,one_pos,one_pos,rfl⟩

theorem ratios_half (hf : Both f) : ∀ a ∈ ratios f, a ≤ 1/2 := by
  rintro _ ⟨s,t,hs,ht,rfl⟩
  exact (path_ratio_bound hf hs ht).2

theorem ratio_le (hf : Both f) (hs : 0 < s) (ht : 0 < t) : pathRatio f s t ≤ alpha f :=
  le_csSup (show BddAbove (ratios f) from ⟨1/2,ratios_half hf⟩) ⟨s,t,hs,ht,rfl⟩

theorem alpha_bounds (hf : Both f) : 0 ≤ alpha f ∧ alpha f ≤ 1/2 :=
  ⟨(path_ratio_bound hf one_pos one_pos).1.trans (ratio_le hf one_pos one_pos),
    csSup_le (ratios_nonempty f) (ratios_half hf)⟩

theorem coefficient_bounds (hf : Both f) : 0 ≤ coefficient f ∧ coefficient f ≤ 1/2 :=
  ⟨sub_nonneg.mpr (alpha_bounds hf).2,sub_le_self _ (alpha_bounds hf).1⟩

theorem alpha_reverse (hf : Both f) : alpha (reverseSites f) = alpha f := by
  have h : ratios (reverseSites f) = ratios f := by
    ext a
    constructor
    · rintro ⟨s,t,hs,ht,rfl⟩
      exact ⟨t,s,ht,hs,(path_ratio_reverse hf ht hs).symm⟩
    rintro ⟨s,t,hs,ht,rfl⟩
    exact ⟨t,s,ht,hs,path_ratio_reverse hf hs ht⟩
  rw [alpha,h,alpha]

theorem ratio_limit_zero {Ω : Type*} {l : Filter Ω} {a b : Ω → ℝ} (hf : Both f)
    (ha : Tendsto a l (𝓝[>] 0)) (hb : Tendsto b l (𝓝[>] 0)) :
    Tendsto (fun i => pathRatio f (a i) (b i)) l (𝓝 (alpha f)) := by
  rw [tendsto_order]
  constructor
  · intro c hc
    obtain ⟨_,⟨s,t,hs,ht,rfl⟩,h⟩ := exists_lt_of_lt_csSup (ratios_nonempty f) hc
    filter_upwards [ha.eventually (Ioc_mem_nhdsGT hs),
      hb.eventually (Ioc_mem_nhdsGT ht)] with i hi hj
    exact h.trans_le (path_ratio_mono hf hs ht hi.1 hj.1 hi.2 hj.2)
  intro c hc
  filter_upwards [ha.eventually eventually_mem_nhdsWithin,
    hb.eventually eventually_mem_nhdsWithin] with i hi hj
  exact (ratio_le hf hi hj).trans_lt hc

theorem ratio_normalized (f : Evaluation) (hx : 0 < x) (hy : 0 < y) (hz : x+y < 1) :
    pathRatio f (x/(1-x-y)) (y/(1-x-y)) = (1-x-y) * threeGain f x y / (x*y) := by
  have hv : 0 < 1-x-y := by linarith
  have he : 1+x/(1-x-y)+y/(1-x-y) = 1/(1-x-y) := by field_simp; ring
  unfold pathRatio pathGain pathLaw threeGain
  rw [he,div_div_div_cancel_right₀ hv.ne',div_div_div_cancel_right₀ hv.ne',div_one,div_one]
  field_simp

theorem three_upper (hf : Both f) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : x+y < 1) :
    threeGain f x y ≤ alpha f * (x*y/(1-x-y)) := by
  have ht := (three_bounds hf hx hy hz.le).2.trans
    (div_le_div_of_nonneg_right (three_info_bound hx hy hz) (by norm_num))
  rcases hx.eq_or_lt with h|hx
  · simp only [← h,zero_mul,zero_div,mul_zero] at ht ⊢
    exact ht
  rcases hy.eq_or_lt with h|hy
  · simp only [← h,mul_zero,zero_div] at ht ⊢
    exact ht
  have hv : 0 < 1-x-y := by linarith
  have h := ratio_le hf (div_pos hx hv) (div_pos hy hv)
  rw [ratio_normalized f hx hy hz,div_le_iff₀ (by positivity)] at h
  rw [← mul_div_assoc,le_div_iff₀ hv,mul_comm]
  exact h


theorem balanced_limit (hf : Both f) :
    Tendsto (fun u => (1-2*u) * threeGain f u u / u^2) (𝓝[>] 0) (𝓝 (alpha f)) := by
  have hu : Tendsto (fun u : ℝ => u) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hv : Tendsto (fun u : ℝ => u/(1-u-u)) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [sub_zero,zero_div,Pi.div_def] using hu.div (((tendsto_const_nhds (x:=(1:ℝ))).sub hu).sub hu) (by norm_num)
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1/2 by norm_num)] with u h
    exact div_pos h.1 (by linarith [h.2])
  apply (ratio_limit_zero hf hv hv).congr'
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1/2 by norm_num)] with u h
  rw [ratio_normalized f h.1 h.1 (by linarith [h.2]),show 1-u-u=1-2*u by ring,pow_two]

theorem balanced_information :
    Tendsto (fun u => (1-2*u) * threeInfo u u / u^2) (𝓝[>] 0) (𝓝 1) := by
  have hu : Tendsto (fun u : ℝ => u) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have ht := (tendsto_const_nhds (x:=(1:ℝ))).sub (hu.const_mul 2)
  rw [mul_zero,sub_zero] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds
  · filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1/2 by norm_num)] with u h
    rw [le_div_iff₀ (pow_pos h.1 _),pow_two]
    exact mul_le_mul_of_nonneg_left (three_info_lower h.1.le h.1.le (by linarith [h.2]))
      (by linarith [h.2])
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1/2 by norm_num)] with u h
  have hh := three_info_bound h.1.le h.1.le (by linarith [h.2])
  rw [le_div_iff₀ (by linarith [h.2])] at hh
  rw [div_le_iff₀ (pow_pos h.1 _),pow_two]
  linarith

theorem balanced_sharp (hf : Both f) :
    Tendsto (fun u => threeGain f u u / threeInfo u u) (𝓝[>] 0) (𝓝 (alpha f)) := by
  have h := (balanced_limit hf).div balanced_information one_ne_zero
  rw [div_one] at h
  apply h.congr'
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1/2 by norm_num)] with u hu
  rw [Pi.div_apply,div_div_div_cancel_right₀ (pow_pos hu.1 2).ne',
    mul_div_mul_left _ _ (by linarith [hu.2])]

theorem best_lower (hf : Both f) {c : ℝ}
    (h : ∀ x y : ℝ, 0 < x → 0 < y → x+y < 1 →
      0 < threeInfo x y → threeGain f x y / threeInfo x y ≤ c) : alpha f ≤ c := by
  apply le_of_tendsto (balanced_sharp hf)
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1/2 by norm_num)] with u hu
  have hs : u+u < 1 := by linarith [hu.2]
  exact h _ _ hu.1 hu.1 hs ((mul_pos hu.1 hu.1).trans_le (three_info_lower hu.1.le hu.1.le hs))

end ATG.Graphs
