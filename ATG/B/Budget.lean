module

public import ATG.B.Success

/-! Exact success exponent under a logarithmic sample budget. -/
@[expose] public section
noncomputable section
namespace ATG.B.Scale
open Real Filter Atoms Crown
open scoped Topology

variable (P : Law) {p c r u : ℝ}

def admissible (c : ℝ) := {p : ℝ | 0 < p ∧ p < 1 ∧ 1/c ≤ binEntropy p}

def tight (c r : ℝ) : Prop :=
  0 < r ∧ 1 ≤ Z P r ∧ tilt P r ∈ admissible c ∧
  (Z P r = 1 ∨ binEntropy (tilt P r) = 1/c)

theorem tight_exists (hc : 1/log 2 < c) : ∃ r, tight P c r := by
  have hl := log_pos (by norm_num : (1:ℝ)<2)
  have hc' := (one_div_lt hl ((by positivity : (0:ℝ) < 1/log 2).trans hc)).mp hc
  by_cases h : 1/c ≤ binEntropy (tilt P (rho P))
  · exact ⟨_,(root P).1,(root P).2.2.ge,⟨tilt_pos P _,tilt_lt P _,h⟩,Or.inl (root P).2.2⟩
  have h₀ : binEntropy (tilt P 0) = log 2 := by
    rw [show tilt P 0 = 2⁻¹ by unfold tilt Z; norm_num,binEntropy_two_inv]
  have hf : Continuous (fun r => binEntropy (tilt P r)) :=
    binEntropy_continuous.comp ((continuous_const_rpow P.hx.ne').div (Zcont P)
      (fun r => (Zpos P r).ne'))
  obtain ⟨r,hr,he⟩ := intermediate_value_Ioo' (root P).1.le hf.continuousOn
    (show 1/c ∈ Set.Ioo (binEntropy (tilt P (rho P))) (binEntropy (tilt P 0)) from
      ⟨lt_of_not_ge h,h₀.symm ▸ hc'⟩)
  exact ⟨r,hr.1,(root P).2.2 ▸ ((Zanti P) hr.2).le,
    ⟨tilt_pos P _,tilt_lt P _,he.ge⟩,Or.inr he⟩

theorem tangent_entropy (hp : 0 < p) (hq : p < 1) (r : ℝ) :
    binEntropy p + r * cost P p ≤ log (Z P r) := by
  have h := tangent hp (tilt_pos P r)
  have h' := tangent (sub_pos.mpr hq) (sub_pos.mpr (tilt_lt P r))
  rw [(log_tilt P r).1] at h
  rw [(log_tilt P r).2] at h'
  rw [entropy,cost]
  linarith only [h,h']

theorem dual_le (hc : 0 < c) (hr : tight P c r) (hp : p ∈ admissible c) :
    power P p ≤ exponent P c r := by
  have hh := binEntropy_pos hp.1 hp.2.1
  have h₀ := hr.1
  have h₁ := mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp hp.2.2) (log_nonneg hr.2.1)
  unfold power exponent
  apply add_le_add le_rfl
  rw [div_le_div_iff₀ hh h₀]
  linarith only [h₁,tangent_entropy P hp.1 hp.2.1 r]

theorem dual_eq (hc : 0 < c) (hr : tight P c r) :
    power P (tilt P r) = exponent P c r := by
  have hh := binEntropy_pos (tilt_pos P r) (tilt_lt P r)
  have h₀ := hr.1
  have h₁ : binEntropy (tilt P r) * c * log (Z P r) = log (Z P r) := by
    rcases hr.2.2.2 with he|he
    · simp [he]
    rw [he,div_mul_cancel₀ _ hc.ne']
    ring
  unfold power exponent
  congr 1
  rw [div_eq_div_iff hh.ne' h₀.ne']
  linarith only [h₁,duality P r]

theorem maximizer (hc : 0 < c) (hr : tight P c r) :
    IsGreatest (power P '' admissible c) (exponent P c r) :=
  ⟨⟨_,hr.2.2.1,dual_eq P hc hr⟩,by rintro _ ⟨_,hp,rfl⟩; exact dual_le P hc hr hp⟩

theorem interior (hc : 1/log 2 < c) (hp : p ∈ admissible c) (hu : u < power P p) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ 1/binEntropy q < c ∧ u < power P q := by
  have hc₀ := (show (0:ℝ) < 1/log 2 from one_div_pos.mpr (log_pos (by norm_num))).trans hc
  have hp₀ := hp.1
  have hp₁ := hp.2.1
  have ht : ContinuousAt (power P) p := by
    have := (binEntropy_pos hp₀ hp₁).ne'
    unfold power cost
    fun_prop
  have h : ∀ᶠ q in 𝓝 p, u < power P q := ht.eventually (lt_mem_nhds hu)
  rcases lt_trichotomy p 2⁻¹ with he|he|he
  · have hh : ∀ᶠ q in 𝓝[>] p, p < q := self_mem_nhdsWithin
    obtain ⟨q,hq,hq₁,hq₂⟩ := (hh.and ((h.and (gt_mem_nhds he)).filter_mono nhdsWithin_le_nhds)).exists
    change q < 2⁻¹ at hq₂
    have hz : q < 1 := by linarith
    refine ⟨q,hp₀.trans hq,hz,(one_div_lt (binEntropy_pos (hp₀.trans hq) hz) hc₀).mpr ?_,hq₁⟩
    exact hp.2.2.trans_lt (binEntropy_strictMonoOn ⟨hp₀.le,he.le⟩ ⟨(hp₀.trans hq).le,hq₂.le⟩ hq)
  · exact ⟨p,hp₀,hp₁,by rw [he,binEntropy_two_inv]; exact hc,hu⟩
  · have hh : ∀ᶠ q in 𝓝[<] p, q < p := self_mem_nhdsWithin
    obtain ⟨q,hq,hq₁,hq₂⟩ := (hh.and ((h.and (lt_mem_nhds he)).filter_mono nhdsWithin_le_nhds)).exists
    change 2⁻¹ < q at hq₂
    have hz : 0 < q := by linarith
    refine ⟨q,hz,hq.trans hp₁,(one_div_lt (binEntropy_pos hz (hq.trans hp₁)) hc₀).mpr ?_,hq₁⟩
    exact hp.2.2.trans_lt (binEntropy_strictAntiOn ⟨hq₂.le,(hq.trans hp₁).le⟩ ⟨he.le,hp₁.le⟩ hq)

theorem capped_lower (hc : 1/log 2 < c) (hr : tight P c r) (hu : u < exponent P c r) :
    ∀ᶠ n in atTop, 0 < capped P c n ∧ u < log (capped P c n)/L n := by
  have hc₀ := (show (0:ℝ) < 1/log 2 from one_div_pos.mpr (log_pos (by norm_num))).trans hc
  rw [← dual_eq P hc₀ hr] at hu
  obtain ⟨q,hq,hq',hd,he⟩ := interior P hc hr.2.2.1 hu
  exact near P hq hq' he hd

theorem constrained (hc : 1/log 2 < c) :
    ∃ v, IsGreatest (power P '' admissible c) v ∧ (∀ᶠ n in atTop, 0 < capped P c n) ∧
      Tendsto (fun n => log (capped P c n) / L n) atTop (𝓝 v) := by
  obtain ⟨r,hr⟩ := tight_exists P hc
  have hc₀ := (show (0:ℝ) < 1/log 2 from one_div_pos.mpr (log_pos (by norm_num))).trans hc
  have hpos := (capped_lower P hc hr (sub_one_lt _)).mono (fun _ h => h.1)
  refine ⟨_,maximizer P hc₀ hr,hpos,tendsto_order.mpr ⟨fun u hu =>
    (capped_lower P hc hr hu).mono (fun _ h => h.2),?_⟩⟩
  intro u hu
  have hv : Tendsto (fun n => exponent P c r + constant P r / L n) atTop
      (𝓝 (exponent P c r)) := by
    simpa using (largeL.const_div_atTop (constant P r)).const_add (exponent P c r)
  filter_upwards [hpos,eventually_ge_atTop 9,largeL.eventually (eventually_gt_atTop 0),
    largeR.eventually (eventually_ge_atTop 0),hv.eventually (gt_mem_nhds hu)] with n h hn hx hy ht
  apply lt_of_le_of_lt _ ht
  rw [div_le_iff₀ hx,add_mul,div_mul_cancel₀ _ hx.ne']
  apply upper_sup h
  rintro s ⟨t,hc',w⟩ hs
  have h₁ := upper_win P hn hs w hr.1
    (mul_le_mul_of_nonneg_right hc' (log_nonneg hr.2.1)) hr.2.1
  have := hr.1
  linarith [div_nonneg hy (show 0 ≤ 2*r by positivity)]

end ATG.B.Scale
