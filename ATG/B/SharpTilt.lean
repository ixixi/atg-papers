module

public import ATG.B.SharpSamples
public import ATG.B.Budget

/-! Varying the density when the sample cap is within a square-root window. -/
@[expose] public section
noncomputable section
namespace ATG.B.Sharp
open Real Filter Atoms Crown Scale
open scoped Topology

variable {p q H M : ℝ}

def slope (p : ℝ) := log (1-p) - log p

theorem slope_ne (hp : 0 < p) (hp' : p < 1) (hn : p ≠ 2⁻¹) : slope p ≠ 0 := by
  intro h
  have he : 1-p = p := log_injOn_pos (sub_pos.mpr hp') hp (sub_eq_zero.mp h)
  exact hn (by linarith)

/-- Applied twice, this gives a quadratic bound for the loss from the entropy tangent. -/
theorem log_gap (hp : 0 < p) (hq : 0 < q) :
    q * (log q - log p) ≤ q-p+(q-p)^2 / p := by
  have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hq hp)) hq.le
  rw [log_div hq.ne' hp.ne'] at h
  apply h.trans_eq
  field_simp
  ring

theorem gap_identity (hp : 0 < p) (hp' : p < 1) (hq : 0 < q) (hq' : q < 1) :
    binEntropy p + (q-p)*slope p - binEntropy q =
      q * log (q/p) + (1-q) * log ((1-q)/(1-p)) := by
  rw [entropy,entropy,slope,log_div hq.ne' hp.ne',
    log_div (sub_pos.mpr hq').ne' (sub_pos.mpr hp').ne']
  ring

theorem entropy_gap (hp : 0 < p) (hp' : p < 1) (hq : 0 < q) (hq' : q < 1) :
    binEntropy p + (q-p) * slope p - (q-p)^2 / (p*(1-p)) ≤ binEntropy q := by
  have hu := sub_pos.mpr hp'
  have h := log_gap hu (sub_pos.mpr hq')
  rw [show (1-q-(1-p))^2=(q-p)^2 by ring] at h
  rw [show (q-p)^2 / (p*(1-p)) = (q-p)^2/p + (q-p)^2/(1-p) by field_simp; ring,
    entropy,entropy,slope]
  linarith only [h,log_gap hp hq]

theorem square_small : Tendsto (fun n => (R n)^2 / L n) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_rpow_atTop 2 (show (0:ℝ) < 1 by norm_num)).tendsto_div_nhds_zero
  simpa only [Function.comp_def,rpow_one,rpow_two,R] using h.comp largeL

/-- All constants are independent of the integer cap in the indicated window. -/
theorem window_scale (hh : 0 < H) (hm : 0 < M) (T B : ℝ) :
    ∀ᶠ n in atTop, ∀ t : ℕ, (L n - t*H)^2 ≤ M*t →
      0 < (t:ℝ) ∧ T ≤ t ∧ (R n/2+B)^2 ≤ t ∧ log t ≤ R n + log (4/H) := by
  filter_upwards [largeL.eventually (eventually_gt_atTop 0),
    largeL.eventually (eventually_ge_atTop (M/H)),
    largeL.eventually (eventually_ge_atTop (T*(3*H))),
    largeR.eventually (eventually_ge_atTop (2*|B|)),
    square_small.eventually (gt_mem_nhds (by positivity : (0:ℝ) < 1/(3*H)))]
    with n hx he ht hy hs
  intro t hw
  have hv := (div_le_iff₀ hh).mp he
  have ha : 2*H*(L n - t*H) ≤ t * H^2 + M := by
    apply le_of_mul_le_mul_left _ hm
    linarith only [sq_nonneg (H*(L n - t*H)-M),mul_le_mul_of_nonneg_left hw (sq_nonneg H)]
  have hb : -2*H*(L n - t*H) ≤ t * H^2 + M := by
    apply le_of_mul_le_mul_left _ hm
    linarith only [sq_nonneg (H*(L n - t*H)+M),mul_le_mul_of_nonneg_left hw (sq_nonneg H)]
  have hl : L n ≤ (t:ℝ)*(3*H) := le_of_mul_le_mul_left (by linarith only [ha,hv]) hh
  have hu : (t:ℝ)*H ≤ 4*L n := le_of_mul_le_mul_left
    (by linarith only [hb,hv,mul_pos hx hh]) hh
  have hp : (0:ℝ) < t := pos_of_mul_pos_left (hx.trans_le hl) (by positivity)
  refine ⟨hp,le_of_mul_le_mul_right (ht.trans hl) (by positivity),?_,?_⟩
  · have hg : 0 ≤ R n/2+B := by linarith [neg_le_abs B]
    have hg' : R n/2+B ≤ R n := by linarith [le_abs_self B]
    have hf := (div_lt_div_iff₀ hx (show (0:ℝ) < 3*H by positivity)).mp hs
    apply le_trans (pow_le_pow_left₀ hg hg' 2)
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < 3*H)
    linarith only [hl,hf]
  have hv' : (t:ℝ) ≤ L n * (4/H) := by
    rw [← mul_div_assoc,le_div_iff₀ hh]
    linarith only [hu]
  have hh' := log_le_log hp hv'
  rw [log_mul hx.ne' (by positivity)] at hh'
  exact hh'

/-- Solve the linear equation at the tilt. The residual entropy cost is bounded. -/
theorem moved (dense : Dense.Layers) (hp : 0 < p) (hp' : p < 1) (hne : p ≠ 2⁻¹) (hm : 0 < M) :
    ∃ B : ℝ, ∀ᶠ n in atTop, ∀ t : ℕ, (L n - t*binEntropy p)^2 ≤ M*t →
      ∃ _hn : NeZero n, ∃ q : ℝ, 0 < q ∧ q < 1 ∧
        t * binEntropy p + t * (q-p) * slope p = L n + R n / 2 + B ∧
        Scale.weight q t < t ∧ Design n t (Scale.weight q t) (t-Scale.weight q t-1) := by
  let ε := min p (1-p)/2
  have hε : 0 < ε := half_pos (lt_min hp (sub_pos.mpr hp'))
  have hl : 2*ε ≤ p := by unfold ε; linarith [min_le_left p (1-p)]
  have hu : 2*ε ≤ 1-p := by unfold ε; linarith [min_le_right p (1-p)]
  obtain ⟨A,T,h⟩ := compact dense hε (by linarith)
  have hd := slope_ne hp hp' hne
  have hh := binEntropy_pos hp hp'
  let K := (2*M+2)/(slope p)^2
  let B := A + log (4/binEntropy p)/2 + K/(p*(1-p))
  refine ⟨B,?_⟩
  filter_upwards [eventually_ge_atTop 3,
    window_scale hh hm (max (T:ℝ) (K/ε^2)) B] with n hn hs
  intro t hw
  obtain ⟨ht,hT,hr,hlog⟩ := hs t hw
  let E := L n - t*binEntropy p + (R n/2+B)
  let q := p + E/(t*slope p)
  have he : t*(q-p)*slope p = E := by
    unfold q
    rw [add_sub_cancel_left]
    field_simp
  have hq : (t:ℝ)*(q-p)^2 ≤ K := by
    unfold K
    rw [le_div_iff₀ (sq_pos_of_ne_zero hd)]
    apply le_of_mul_le_mul_left _ ht
    rw [show (t:ℝ)*((t:ℝ)*(q-p)^2*slope p^2) = (t*(q-p)*slope p)^2 by ring,he]
    unfold E
    linarith only [sq_nonneg (L n - t*binEntropy p - (R n/2+B)),hw,hr]
  have hu' := (div_le_iff₀ (sq_pos_of_pos hε)).mp (le_of_max_le_right hT)
  have hh' := sq_le_sq.mp (le_of_mul_le_mul_left (hq.trans hu') ht)
  rw [abs_of_pos hε] at hh'
  have he₁ : ε ≤ q := by linarith only [hl,(abs_le.mp hh').1]
  have he₂ : q ≤ 1-ε := by linarith only [hu,(abs_le.mp hh').2]
  have hne' : NeZero n := ⟨by omega⟩
  have hq₀ := hε.trans_le he₁
  have hq₁ : q < 1 := by linarith
  refine ⟨hne',q,hq₀,hq₁,by unfold E at he; linarith only [he],
    h t (Nat.cast_le.mp (le_of_max_le_left hT)) q he₁ he₂ n hn ?_⟩
  have hloss := div_le_div_of_nonneg_right hq (mul_pos hp (sub_pos.mpr hp')).le
  have hlow := mul_le_mul_of_nonneg_left (entropy_gap hp hp' hq₀ hq₁) ht.le
  rw [mul_sub,← mul_div_assoc] at hlow
  unfold E B at he
  linarith only [he,hlog,hloss,hlow]

end ATG.B.Sharp
