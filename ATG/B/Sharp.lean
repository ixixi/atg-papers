module

public import ATG.B.SharpLower
public import ATG.B.Density

/-! Constant-factor success laws with and without a sample budget. -/
@[expose] public section
noncomputable section
namespace ATG.B.Sharp
open Real Filter Atoms Crown Scale
open scoped Topology

variable (P : Law) {r c s b K m M : ℝ} {n t : ℕ}

def upTo (n t : ℕ) := sSup {s | ∃ j : ℕ, j ≤ t ∧ Win P n j s}

/-- In addition to the two bounds on the optimum, demand an explicit deterministic
witness at an allowed sample count for the lower bound. -/
def comparison (n : ℕ) (allowed : ℕ → Prop) (opt model A B : ℝ) : Prop :=
  0 < opt ∧ A * model ≤ opt ∧ opt ≤ B * model ∧
    ∃ (t : ℕ) (s : ℝ), allowed t ∧ selected P n t s ∧ A * model ≤ s

theorem upper (hn : 9 ≤ n) (hx : 0 < L n) (hr : 0 < r) (hz : 1 ≤ Z P r)
    (hs : 0 < s) (hw : Win P n t s) (hb : t * log (Z P r) ≤ b * log (Z P r)) :
    r * log s ≤ score P n r b + r * constant P r := by
  have hh := upper_win P hn hs hw hr (c := b/L n) (by rwa [div_mul_cancel₀ _ hx.ne']) hz
  have he := scaled P (b/L n) r (L n) (R n) hr.ne'
  rw [div_mul_cancel₀ _ hx.ne'] at he
  unfold score constant at *
  have hk : r * (corr (Scale.tilt P r) / r) = corr (Scale.tilt P r) := mul_div_cancel₀ _ hr.ne'
  linarith only [he,hk,mul_le_mul_of_nonneg_left hh hr.le]

theorem compare {S : Set ℝ} {allowed : ℕ → Prop} (hn : 9 ≤ n) (hx : 0 < L n)
    (hr : 0 < r) (hz : 1 ≤ Z P r) (hm : 0 < m) (he : r * log m = score P n r b)
    (hS : ∀ u ∈ S, ∃ j : ℕ, Win P n j u ∧ j * log (Z P r) ≤ b * log (Z P r))
    (ht : allowed t) (hs : selected P n t s) (hs' : s ∈ S) (h : score P n r b - K ≤ r * log s) :
    comparison P n allowed (sSup S) m (exp (-K/r)) (exp (constant P r)) := by
  have hw : s ≤ sSup S := le_csSup ⟨1,by
    intro u hu
    obtain ⟨_,w,_⟩ := hS u hu
    exact (win_bounds w).2⟩ hs'
  have hlo : exp (-K/r) * m ≤ s := by
    apply (log_le_log_iff (by positivity) hs.1).mp
    rw [log_mul (by positivity) hm.ne',log_exp]
    apply le_of_mul_le_mul_left _ hr
    rw [mul_add,mul_div_cancel₀ _ hr.ne',he]
    linarith
  have hv := hs.1.trans_le hw
  refine ⟨hv,hlo.trans hw,?_,t,s,ht,hs,hlo⟩
  apply (log_le_log_iff hv (by positivity)).mp
  rw [log_mul (by positivity) hm.ne',log_exp]
  apply upper_sup hv
  intro u hu hp
  obtain ⟨j,w,hj⟩ := hS u hu
  apply le_of_mul_le_mul_left _ hr
  rw [mul_add,he,add_comm]
  exact upper P hn hx hr hz hp w hj

theorem model_log (hn : 0 < n) (hx : 0 < L n) (hr : 0 < r) (b : ℝ) :
    r * log ((n:ℝ)^(1-1/r) * (L n)^(-(1/(2*r))) * (Z P r)^(b/r)) = score P n r b := by
  have hp := Zpos P r
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_rpow (by positivity),log_rpow hx,log_rpow hp]
  unfold score R L
  field_simp
  ring

theorem sample_count :
    ∃ C : ℝ, ∀ᶠ n in atTop, IsLeast (sizes P n) (minimum P n) ∧
      |(minimum P n : ℝ) * log 2 - (L n + R n / 2)| ≤ C :=
  samples Dense.layers P

theorem unrestricted :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ᶠ n : ℕ in atTop,
      comparison P n (fun _ => True) (best P n)
        ((n:ℝ)^(1-1/rho P) * (L n)^(-(1/(2*rho P)))) A B := by
  have hr := (root P).1
  have hz := (root P).2.2
  obtain ⟨_,K,h⟩ := fixed_lower P Dense.layers hr hz
  refine ⟨exp (-K/rho P),exp (constant P (rho P)),exp_pos _,exp_pos _,?_⟩
  filter_upwards [h,eventually_ge_atTop 9,largeL.eventually (eventually_gt_atTop 0)] with n hs hn hx
  obtain ⟨t,s,hsel,_,hlo⟩ := hs
  have hh := model_log P (show 0 < n by omega) hx hr 0
  rw [zero_div,rpow_zero,mul_one] at hh
  refine compare P hn hx hr hz.ge (by positivity) hh ?_ (t := t) trivial hsel ⟨t,hsel.2.1⟩ hlo
  rintro u ⟨j,w⟩
  exact ⟨j,w,by simp [hz]⟩

/-- The same constants work at every integer cap throughout the window.
The deterministic tests use exactly the cap. -/
theorem window (hr : 0 < r) (hr' : r ≤ rho P) (hne : Scale.tilt P r ≠ 2⁻¹) (hm : 0 < M) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ᶠ n : ℕ in atTop, ∀ t : ℕ,
      (L n - t * binEntropy (Scale.tilt P r))^2 ≤ M*t →
      comparison P n (· = t) (upTo P n t)
        ((n:ℝ)^(1-1/r) * (L n)^(-(1/(2*r))) * (Z P r)^(t/r)) A B := by
  have hz : 1 ≤ Z P r := (root P).2.2 ▸ (Zanti P).antitone hr'
  obtain ⟨K,h⟩ := window_lower P Dense.layers hr hne hm
  refine ⟨exp (-K/r),exp (constant P r),exp_pos _,exp_pos _,?_⟩
  filter_upwards [h,eventually_ge_atTop 9,largeL.eventually (eventually_gt_atTop 0)] with n hs hn hx
  intro t ht
  obtain ⟨s,hsel,hlo⟩ := hs t ht
  have hp := Zpos P r
  refine compare P hn hx hr hz (by positivity) (model_log P (by omega : 0 < n) hx hr t)
    ?_ (t := t) rfl hsel ⟨t,le_rfl,hsel.2.1⟩ hlo
  rintro u ⟨j,hj,w⟩
  exact ⟨j,w,mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) (log_nonneg hz)⟩

theorem budget (hc : 1/log 2 < c) (hr : tight P c r) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ᶠ n : ℕ in atTop,
      comparison P n (fun t => (t:ℝ) ≤ c*L n) (capped P c n)
        ((n:ℝ)^(exponent P c r) * (L n)^(-(1/(2*r)))) A B := by
  obtain ⟨K,h⟩ := budget_lower P Dense.layers hc hr
  refine ⟨exp (-K/r),exp (constant P r),exp_pos _,exp_pos _,?_⟩
  filter_upwards [h,eventually_ge_atTop 9,largeL.eventually (eventually_gt_atTop 0)] with n hs hn hx
  obtain ⟨t,s,ht,hsel,hlo⟩ := hs
  have hh : r * log ((n:ℝ)^(exponent P c r) * (L n)^(-(1/(2*r)))) = score P n r (c*L n) := by
    rw [log_mul (by positivity) (by positivity),log_rpow (by positivity),log_rpow hx]
    have := hr.1
    unfold score exponent R L
    field_simp
    ring
  refine compare P hn hx hr.1 hr.2.1 (by positivity) hh ?_ ht hsel ⟨t,ht,hsel.2.1⟩ hlo
  rintro u ⟨j,hj,w⟩
  exact ⟨j,w,mul_le_mul_of_nonneg_right hj (log_nonneg hr.2.1)⟩

end ATG.B.Sharp
