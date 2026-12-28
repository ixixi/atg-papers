module

public import ATG.B.SharpTilt

/-! Deterministic success at a fixed density and in a window of sample budgets. -/
@[expose] public section
noncomputable section
namespace ATG.B.Sharp
open Real Filter Atoms Crown Scale
open scoped Topology

variable (P : Law) {p q r c M s : ℝ} {t n : ℕ}

/-- Each side accepts precisely the indicated labels of a uniform design. -/
def selected (n t : ℕ) (s : ℝ) : Prop :=
  0 < s ∧ Win P n t s ∧ ∃ _hn : NeZero n, ∃ k : ℕ, k < t ∧ Design n t k (t-k-1) ∧
    s = 2*n * (P.x^k * P.y^(t-k-1) * P.z)

def rounding := log 2 - log P.x - log P.y - log P.z

theorem rounded [NeZero n] (hn : 3 ≤ n) (hp : 0 < p) (hk : Scale.weight p t < t)
    (hd : Design n t (Scale.weight p t) (t-Scale.weight p t-1)) :
    ∃ s, selected P n t s ∧ |log s - (L n + t * cost P p)| ≤ rounding P := by
  let k := Scale.weight p t
  have hk' : k < t := hk
  have hu : (k:ℝ) ≤ t*p := Nat.floor_le (by positivity)
  have hv : (t:ℝ)*p < k+1 := Nat.lt_floor_add_one _
  have ht : 0 < (t:ℝ) := by exact_mod_cast (show 0 < t by omega)
  have hb : (↑(t-k-1:ℕ):ℝ) = t-k-1 := by
    rw [Nat.cast_sub (by omega),Nat.cast_sub hk'.le,Nat.cast_one]
  have hz : t-k-(t-k-1) = 1 := by omega
  refine ⟨2*n*mass P t k (t-k-1),
    ⟨mul_pos (by positivity) (mass_pos _ _ _ _),realize hn hd P,inferInstance,k,hk,hd,?_⟩,?_⟩
  · rw [mass,hz,pow_one]
  rw [log_mul (by positivity) (mass_pos _ _ _ _).ne',log_mul (by norm_num) (by positivity),
    log_mass,hb,hz,Nat.cast_one]
  have hx := log_neg P.hx (px P)
  have hy := log_neg P.hy (py P)
  have h₁ := mul_le_mul_of_nonpos_right (show (t:ℝ)*p-1 ≤ k by linarith) hx.le
  have h₂ := mul_le_mul_of_nonpos_right (show (t:ℝ)*(1-p)-1 ≤ t-k-1 by linarith) hy.le
  have h₃ := mul_le_mul_of_nonpos_right hu hx.le
  have h₄ := mul_le_mul_of_nonpos_right (show (t:ℝ)-k-1 ≤ t*(1-p) by linarith) hy.le
  unfold L cost rounding
  apply abs_le.mpr
  constructor <;> linarith only [h₁,h₂,h₃,h₄,hx,hy,log_neg P.hz (pz P),
    log_pos (by norm_num : (1:ℝ)<2)]

theorem deterministic {n t : ℕ} {s : ℝ} (hn : 3 ≤ n) (hs : selected P n t s) :
    ∃ _hn : NeZero n, ∃ A B : Fin n → Cycle.Word t, Function.Injective A ∧ Function.Injective B ∧
      ∀ u, Cycle.iid t P.z P.x P.y u * Blocks.keep A u.1 * Blocks.keep B u.2 =
        s * Mixed.target A B u := by
  obtain ⟨hne,k,hk,⟨S,T,h,ha,hb⟩,he⟩ := hs.2.2
  have hw := design_filter hn h ha hb P
  rw [mass,show t-k-(t-k-1) = 1 by omega,pow_one,← he] at hw
  exact ⟨hne,hw⟩

/-- The score is the logarithm of the target order multiplied by the tilt parameter. -/
def score (n : ℕ) (r b : ℝ) := r*L n - L n - R n/2 + b * log (Z P r)

theorem adjusted_cost (q r : ℝ) :
    r * cost P q = log (Z P r) - binEntropy (Scale.tilt P r) - (q-Scale.tilt P r) * slope (Scale.tilt P r) := by
  have h := duality P r
  unfold slope
  rw [(log_tilt P r).1,(log_tilt P r).2]
  unfold cost at *
  linarith only [h]

/-- The loss in the linear entropy estimate is the only lost term in the exchange. -/
theorem balance (t : ℕ) (r : ℝ) (hq : 0 < q) (hq' : q < 1) :
    let p := Scale.tilt P r
    let E := t*(q-p)*slope p
    let D := t*binEntropy p + E - t*binEntropy q
    0 ≤ D ∧ D ≤ t*(q-p)^2 / (p*(1-p)) ∧
    t*binEntropy q = t*binEntropy p + E - D ∧
    r*t*cost P q = r*t*cost P p - E := by
  dsimp only
  have ht : (0:ℝ) ≤ t := by positivity
  have h₁ := mul_le_mul_of_nonneg_left (tangent_entropy P hq hq' r) ht
  have h₂ := mul_le_mul_of_nonneg_left
    (entropy_gap (tilt_pos P r) (tilt_lt P r) hq hq') ht
  have h₃ := congrArg (fun x : ℝ => t*x) (adjusted_cost P q r)
  have h₄ := congrArg (fun x : ℝ => t*x) (duality P r)
  rw [mul_sub,← mul_div_assoc] at h₂
  exact ⟨by linarith only [h₁,h₃],by linarith only [h₂],by ring,by linarith only [h₃,h₄]⟩

theorem window_lower (dense : Dense.Layers) (hr : 0 < r) (hne : Scale.tilt P r ≠ 2⁻¹) (hm : 0 < M) :
    ∃ K : ℝ, ∀ᶠ n in atTop, ∀ t : ℕ, (L n - t*binEntropy (Scale.tilt P r))^2 ≤ M*t →
      ∃ s, selected P n t s ∧ score P n r t - K ≤ r * log s := by
  obtain ⟨B,h⟩ := moved dense (tilt_pos P r) (tilt_lt P r) hne hm
  refine ⟨B + r*rounding P,?_⟩
  filter_upwards [h,eventually_ge_atTop 3] with n hs hn
  intro t ht
  obtain ⟨_,q,hq,_,he,hk,hd⟩ := hs t ht
  obtain ⟨s,hsel,hcost⟩ := rounded P hn hq hk hd
  refine ⟨s,hsel,?_⟩
  unfold score
  linarith only [mul_le_mul_of_nonneg_left (abs_le.mp hcost).1 hr.le,
    congrArg (fun x : ℝ => t*x) (adjusted_cost P q r),he]

theorem fixed_lower (dense : Dense.Layers) (hr : 0 < r) (hz : Z P r = 1) :
    ∃ B K : ℝ, ∀ᶠ n in atTop, ∃ (t : ℕ) (s : ℝ), selected P n t s ∧
      (t:ℝ) * binEntropy (Scale.tilt P r) ≤ L n + R n / 2 + B ∧
      score P n r 0 - K ≤ r * log s := by
  obtain ⟨B,h⟩ := fixed dense (tilt_pos P r) (tilt_lt P r)
  refine ⟨B,B+r*rounding P,?_⟩
  filter_upwards [h,eventually_ge_atTop 3] with n hs hn
  obtain ⟨_,t,_,ht,hk,hd⟩ := hs
  obtain ⟨s,hsel,hcost⟩ := rounded P hn (tilt_pos P r) hk hd
  refine ⟨t,s,hsel,ht,?_⟩
  have hu := duality P r
  rw [hz,log_one] at hu
  unfold score
  linarith only [mul_le_mul_of_nonneg_left (abs_le.mp hcost).1 hr.le,
    congrArg (fun x : ℝ => t*x) hu,ht]

theorem slack_size {H : ℝ} (hc : 0 < c) (hh : 1/c < H) (B : ℝ) :
    ∀ᶠ n in atTop, ∀ t : ℕ, (t:ℝ)*H ≤ L n + R n / 2 + B → (t:ℝ) ≤ c*L n := by
  have hd : 0 < c*H-1 := by linarith [(div_lt_iff₀ hc).mp hh]
  have hp := (show 0 < 1/c by positivity).trans hh
  filter_upwards [largeL.eventually (eventually_gt_atTop 0),small.eventually (gt_mem_nhds hd),
    (largeL.const_div_atTop B).eventually (gt_mem_nhds (half_pos hd))] with n hx hr hb
  intro t ht
  apply le_of_mul_le_mul_right _ hp
  linarith only [ht,(div_lt_iff₀ hx).mp hr,(div_lt_iff₀ hx).mp hb]

theorem floor_window (hc : 0 < c) :
    ∀ᶠ n in atTop, ∃ t : ℕ, (t:ℝ) ≤ c * L n ∧ c * L n < t + 1 ∧
      (L n - t*(1/c))^2 ≤ (1/c)^2*t := by
  filter_upwards [largeL.eventually (eventually_ge_atTop (1/c))] with n hx
  have he : 1 ≤ c * L n := by linarith [(div_le_iff₀ hc).mp hx]
  let t := ⌊c * L n⌋₊
  have hl : (t:ℝ) ≤ c * L n := Nat.floor_le (by linarith)
  have hu : c * L n < t+1 := Nat.lt_floor_add_one _
  have ht : (1:ℝ) ≤ t := by exact_mod_cast (Nat.one_le_floor_iff _).mpr he
  refine ⟨t,hl,hu,le_trans (pow_le_pow_left₀ ?_ ?_ 2) (le_mul_of_one_le_right (sq_nonneg _) ht)⟩
  · field_simp
    linarith
  · field_simp
    linarith

theorem budget_lower (dense : Dense.Layers) (hc : 1/log 2 < c) (hr : tight P c r) :
    ∃ K : ℝ, ∀ᶠ n in atTop, ∃ (t : ℕ) (s : ℝ), (t:ℝ) ≤ c*L n ∧ selected P n t s ∧
      score P n r (c*L n) - K ≤ r * log s := by
  have hl := log_pos (show (1:ℝ)<2 by norm_num)
  have hc' := (show 0 < 1/log 2 by positivity).trans hc
  rcases hr.2.2.1.2.2.eq_or_lt with he|he
  · have hne : Scale.tilt P r ≠ 2⁻¹ := binEntropy_lt_log_two.mp
      (he ▸ (one_div_lt hl hc').mp hc)
    obtain ⟨K,h⟩ := window_lower P dense hr.1 hne (show 0 < (1/c)^2 by positivity)
    refine ⟨K+log (Z P r),?_⟩
    filter_upwards [h,floor_window hc'] with n hs hf
    obtain ⟨t,ht,hu,hw⟩ := hf
    rw [← he] at hs
    obtain ⟨s,hsel,hcost⟩ := hs t hw
    refine ⟨t,s,ht,hsel,?_⟩
    unfold score at hcost ⊢
    linarith only [hcost,mul_le_mul_of_nonneg_right hu.le (log_nonneg hr.2.1)]
  have hz := hr.2.2.2.resolve_right he.ne'
  obtain ⟨B,K,h⟩ := fixed_lower P dense hr.1 hz
  refine ⟨K,?_⟩
  filter_upwards [h,slack_size hc' he B] with n hs ht
  obtain ⟨t,s,hsel,hs,hcost⟩ := hs
  exact ⟨t,s,ht t hs,hsel,by simpa [score,hz] using hcost⟩

end ATG.B.Sharp
