module

public import ATG.B.Achieve

/-! A tilted binomial converse and the unrestricted optimal exponent. -/
@[expose] public section
noncomputable section
namespace ATG.B.Scale

open Real Filter Atoms Crown
open scoped Topology

variable (P : Law) {r s c : ℝ} {n t : ℕ}

def Z (r : ℝ) := P.x ^ r + P.y ^ r
def tilt (r : ℝ) := P.x ^ r / Z P r

theorem Zpos (r : ℝ) : 0 < Z P r := add_pos (rpow_pos_of_pos P.hx _) (rpow_pos_of_pos P.hy _)

theorem Zanti : StrictAnti (Z P) := fun _ _ h =>
  add_lt_add (rpow_lt_rpow_of_exponent_gt P.hx (px P) h)
    (rpow_lt_rpow_of_exponent_gt P.hy (py P) h)

theorem Zcont : Continuous (Z P) :=
  (continuous_const_rpow P.hx.ne').add (continuous_const_rpow P.hy.ne')

theorem exists_root : ∃! r, 0 < r ∧ r < 1 ∧ Z P r = 1 := by
  have he : (1:ℝ) ∈ Set.Ioo (Z P 1) (Z P 0) := by
    simp [Z]; linarith [P.total,P.hz]
  obtain ⟨r,hr,he⟩ := intermediate_value_Ioo' zero_le_one (Zcont P).continuousOn he
  exact ⟨r,⟨hr.1,hr.2,he⟩,fun _ hy => (Zanti P).injective (hy.2.2.trans he.symm)⟩

def rho := (exists_root P).exists.choose

theorem root : 0 < rho P ∧ rho P < 1 ∧ Z P (rho P) = 1 :=
  (exists_root P).exists.choose_spec

theorem tilt_pos (r : ℝ) : 0 < tilt P r := div_pos (rpow_pos_of_pos P.hx _) (Zpos P r)

theorem tilt_lt (r : ℝ) : tilt P r < 1 := (div_lt_one (Zpos P r)).mpr
  (lt_add_of_pos_right _ (rpow_pos_of_pos P.hy _))

theorem log_tilt (r : ℝ) : log (tilt P r) = r * log P.x - log (Z P r) ∧
    log (1-tilt P r) = r * log P.y - log (Z P r) := by
  have he : 1-tilt P r = P.y ^ r / Z P r := by
    unfold tilt
    rw [one_sub_div (Zpos P r).ne']
    simp [Z]
  rw [he,tilt,log_div (rpow_pos_of_pos P.hx _).ne' (Zpos P r).ne',
    log_div (rpow_pos_of_pos P.hy _).ne' (Zpos P r).ne',log_rpow P.hx,log_rpow P.hy]
  exact ⟨rfl,rfl⟩

theorem duality (r : ℝ) :
    binEntropy (tilt P r) + r * cost P (tilt P r) = log (Z P r) := by
  rw [entropy,(log_tilt P r).1,(log_tilt P r).2,cost]
  ring

def exponent (c r : ℝ) := 1 + (-1+c*log (Z P r))/r
def constant (r : ℝ) := log 2 + corr (tilt P r) / r

theorem scaled (c r x y : ℝ) (hr : r ≠ 0) :
    r * (exponent P c r * x - y/(2*r) + constant P r) =
      r * log 2 + r * x - x - y/2 + corr (tilt P r) + (c*x)*log (Z P r) := by
  unfold exponent constant
  field_simp
  ring

theorem upper_win (hn : 9 ≤ n) (hs : 0 < s) (w : Win P n t s) (hr : 0 < r)
    (hc : t * log (Z P r) ≤ c*L n * log (Z P r)) (hz : 1 ≤ Z P r) :
    log s ≤ exponent P c r * L n - R n/(2*r) + constant P r := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨a,b,hab,hw,he⟩ := Orders.witness (by omega) hs w
  have ht := correction (tilt_pos P r) (tilt_lt P r) hn hw
  rw [(log_tilt P r).1,(log_tilt P r).2] at ht
  have hn' : 0 < n := by omega
  have h := log_le_log hs he
  rw [log_mul (by positivity) (mass_pos _ _ _ _).ne',log_mass,
    log_mul (by norm_num) (by positivity)] at h
  have h' := mul_nonpos_of_nonneg_of_nonpos
    (show (0:ℝ) ≤ (↑(t-a-b:ℕ):ℝ) by positivity) (log_neg P.hz (pz P)).le
  have ha := mul_le_mul_of_nonneg_right (show (a:ℝ)+b ≤ t by exact_mod_cast hab.le)
    (log_nonneg hz)
  apply le_of_mul_le_mul_left _ hr
  rw [scaled P c r (L n) (R n) hr.ne']
  change log s ≤ log 2 + L n + _ at h
  linarith only [mul_le_mul_of_nonneg_left h hr.le,mul_nonpos_of_nonneg_of_nonpos hr.le h',
    ht,ha,hc]

theorem upper_sup {S : Set ℝ} {u : ℝ} (hu : 0 < sSup S)
    (h : ∀ s ∈ S, 0 < s → log s ≤ u) : log (sSup S) ≤ u := by
  apply (log_le_iff_le_exp hu).mpr
  have hn : S.Nonempty := by
    by_contra! h
    simp [h] at hu
  apply csSup_le hn
  intro s hs
  rcases le_or_gt s 0 with he | he
  · exact he.trans (exp_pos _).le
  exact (log_le_iff_le_exp he).mp (h s hs he)

def rate := 1-1/rho P

theorem rho_power : power P (tilt P (rho P)) = rate P := by
  have h := duality P (rho P)
  rw [(root P).2.2,log_one] at h
  have hp := binEntropy_pos (tilt_pos P (rho P)) (tilt_lt P _)
  have hr := (root P).1
  unfold power rate
  field_simp
  linarith

theorem bounds :
    ∀ᶠ n in atTop, 0 < best P n ∧
      rate P * L n - K P (tilt P (rho P)) * R n ≤ log (best P n) ∧
      log (best P n) ≤ rate P * L n - R n/(2*rho P) + constant P (rho P) := by
  filter_upwards [lower P (tilt_pos P (rho P)) (tilt_lt P _),eventually_ge_atTop 9] with n h hn
  rw [rho_power] at h
  refine ⟨h.1,h.2,upper_sup h.1 ?_⟩
  rintro s ⟨t,w⟩ hs
  have h₁ := upper_win P (c := 0) hn hs w (root P).1
    (by rw [(root P).2.2,log_one]; simp) (root P).2.2.ge
  simpa [exponent,rate,sub_eq_add_neg,neg_div] using h₁

theorem limit : Tendsto (fun n => log (best P n) / L n) atTop (𝓝 (rate P)) := by
  let K' := K P (tilt P (rho P))
  have hl : Tendsto (fun n => rate P - K' * (R n / L n)) atTop (𝓝 (rate P)) := by
    simpa using tendsto_const_nhds.sub (small.const_mul K') (a := rate P)
  have hu : Tendsto (fun n => rate P + constant P (rho P) / L n) atTop (𝓝 (rate P)) := by
    simpa using (largeL.const_div_atTop (constant P (rho P))).const_add (rate P)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
  · filter_upwards [bounds P,largeL.eventually (eventually_gt_atTop 0)] with n h hx
    rw [le_div_iff₀ hx,sub_mul,mul_assoc,div_mul_cancel₀ _ hx.ne']
    exact h.2.1
  · filter_upwards [bounds P,largeL.eventually (eventually_gt_atTop 0),
      largeR.eventually (eventually_ge_atTop 0)] with n h hx hy
    rw [div_le_iff₀ hx,add_mul,div_mul_cancel₀ _ hx.ne']
    have := (root P).1
    linarith [h.2.2,div_nonneg hy (show 0 ≤ 2*rho P by positivity)]

end ATG.B.Scale
