module

public import ATG.B.Atoms
public import ATG.B.Tags
public import ATG.B.Orders

/-! Entropy-scale construction and matching order of the sample overhead. -/
@[expose] public section
noncomputable section
namespace ATG.B.Scale
open Real Filter Atoms Crown
open scoped Topology

def L (n : ℕ) := log n
def R (n : ℕ) := log (L n)

theorem largeL : Tendsto L atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem largeR : Tendsto R atTop atTop := tendsto_log_atTop.comp largeL

theorem small : Tendsto (fun n => R n / L n) atTop (𝓝 0) :=
  isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp largeL

def blocks (p : ℝ) (n : ℕ) := ⌈(L n + R n) / binEntropy p⌉₊
def weight (p : ℝ) (m : ℕ) := ⌊(m:ℝ)*p⌋₊
def extra (m : ℕ) := Nat.clog 2 m

def M (p : ℝ) := 1/binEntropy p + 1
def D := 2/log 2 + 1

variable {p : ℝ} {n m : ℕ}

theorem ceil_bounds {h x y : ℝ} (hh : 0 < h) (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hy' : y ≤ x) (hm : m = ⌈(x+y)/h⌉₊) :
    x + y ≤ m*h ∧ (m:ℝ) ≤ x/h + (1/h + 1)*y ∧ (m:ℝ) ≤ (2/h+1)*x := by
  subst m
  have he := Nat.ceil_lt_add_one (show 0 ≤ (x+y)/h by apply div_nonneg <;> linarith)
  refine ⟨(div_le_iff₀ hh).mp (Nat.le_ceil _),he.le.trans ?_,he.le.trans ?_⟩
  · rw [add_div]
    linarith [show (1/h + 1)*y = y/h+y by ring]
  · rw [add_div]
    linarith [div_le_div_of_nonneg_right hy' hh.le,show (2/h + 1)*x = x/h+x/h+x by ring]

theorem growth (hp : 0 < p) (hq : p < 1) :
    ∀ᶠ n in atTop, 3 ≤ n ∧ 1 ≤ L n ∧ 1 ≤ R n ∧
      2 ≤ (blocks p n : ℝ) ∧ 1 ≤ (blocks p n : ℝ)*p ∧ 1 ≤ (blocks p n : ℝ)*(1-p) ∧
      (blocks p n : ℝ) ≤ L n/binEntropy p + M p * R n ∧
      L n + log (blocks p n)/2 + loss p ≤ blocks p n * binEntropy p ∧
      log (blocks p n) ≤ 2 * R n := by
  have hh := binEntropy_pos hp hq
  let h := binEntropy p
  let C := 2/h+1
  have hC : 0 < C := by unfold C h; positivity
  filter_upwards [eventually_ge_atTop 3,largeL.eventually (eventually_ge_atTop 1),
    largeR.eventually (eventually_ge_atTop 1),largeL.eventually (eventually_ge_atTop (2*h)),
    largeL.eventually (eventually_ge_atTop (1/p*h)),
    largeL.eventually (eventually_ge_atTop (1/(1-p)*h)),
    largeR.eventually (eventually_ge_atTop (log C)),
    largeR.eventually (eventually_ge_atTop (log C + 2*loss p))] with n hn hx hy h2 hx' hy' hc hd
  have hx0 : 0 < L n := by linarith
  obtain ⟨h₁,h₂,h₃⟩ := ceil_bounds hh hx hy
    (show R n ≤ L n from (log_le_sub_one_of_pos hx0).trans (by linarith))
    (show blocks p n = _ from rfl)
  have hm : (2:ℝ) ≤ blocks p n := le_of_mul_le_mul_right (by linarith) hh
  have hm0 : (0:ℝ) < blocks p n := by linarith
  have he := log_le_log hm0 h₃
  rw [log_mul hC.ne' hx0.ne'] at he
  change log (blocks p n) ≤ log C + R n at he
  exact ⟨hn,hx,hy,hm,(div_le_iff₀ hp).mp (le_of_mul_le_mul_right (by linarith) hh),
    (div_le_iff₀ (sub_pos.mpr hq)).mp (le_of_mul_le_mul_right (by linarith) hh),
    h₂,by linarith,by linarith⟩

theorem extra_le (hm : 2 ≤ m) : (extra m:ℝ) ≤ log m / log 2 + 1 := by
  have hu := Nat.pow_pred_clog_lt_self 2 (show 1 < m from hm)
  have hh := Nat.clog_pos (show 1 < 2 by decide) hm
  have he : (2:ℝ)^(Nat.clog 2 m-1) < m := by exact_mod_cast hu
  have hf := log_lt_log (by positivity) he
  rw [log_pow,Nat.cast_sub hh,Nat.cast_one] at hf
  unfold extra
  linarith [(lt_div_iff₀ (log_pos (by norm_num : (1:ℝ)<2))).mpr hf]

theorem packing (hp : 0 < p) (hq : p < 1) (h₁ : 1 ≤ (m:ℝ)*p) (h₂ : 1 ≤ (m:ℝ)*(1-p))
    (hn : 3 ≤ n) (hm : L n + log m / 2 + loss p ≤ m * binEntropy p) :
    1 ≤ weight p m ∧ weight p m < m ∧ n ≤ m.choose (weight p m) := by
  let k := weight p m
  have hk : 1 ≤ k := (Nat.one_le_floor_iff _).mpr h₁
  have hk' : (k:ℝ) ≤ m*p := Nat.floor_le (by linarith)
  have he : (m:ℝ)*p < k+1 := Nat.lt_floor_add_one _
  have hl : k < m := by exact_mod_cast (show (k:ℝ) < m by linarith)
  refine ⟨hk,hl,?_⟩
  have hb := binom_ge (a := k) (b := m-k) hp hq hk (by omega)
  have hf : (k:ℝ) + (↑(m-k:ℕ):ℝ) = m := by exact_mod_cast (show k+(m-k) = m by omega)
  rw [hf,show k+(m-k) = m by omega] at hb
  specialize hb h₁ h₂ (by linarith) (by linarith)
  have hb' : log n ≤ log (m.choose k) := by change L n ≤ _; linarith
  have ha := Nat.choose_pos hl.le
  have hne : 0 < n := by omega
  exact_mod_cast (log_le_log_iff (by positivity) (by positivity)).mp hb'

theorem construction (hp : 0 < p) (hq : p < 1) :
    ∀ᶠ n in atTop, ∃ _hn : NeZero n, 3 ≤ n ∧ 1 ≤ R n ∧
      L n / binEntropy p ≤ (blocks p n:ℝ) ∧
      (blocks p n:ℝ) ≤ L n / binEntropy p + M p * R n ∧
      (extra (blocks p n):ℝ) ≤ D * R n ∧
      weight p (blocks p n) < blocks p n ∧
      Design n (blocks p n+6*extra (blocks p n)) (weight p (blocks p n)+extra (blocks p n))
        (blocks p n-weight p (blocks p n)-1+4*extra (blocks p n)) := by
  filter_upwards [growth hp hq] with n h
  obtain ⟨hn,hx,hy,h2,h₁,h₂,h₃,h₄,h₅⟩ := h
  obtain ⟨hk,hk',hc⟩ := packing hp hq h₁ h₂ hn h₄
  have hm : 2 ≤ blocks p n := by exact_mod_cast h2
  have hu : (extra (blocks p n):ℝ) ≤ D * R n := by
    apply (extra_le hm).trans
    unfold D
    linarith [div_le_div_of_nonneg_right h₅ (log_pos (by norm_num : (1:ℝ) < 2)).le,
      show (2/log 2+1)*R n = (2*R n)/log 2+R n by ring]
  have : NeZero n := ⟨by omega⟩
  refine ⟨this,hn,hy,?_,h₃,hu,hk',Tags.design hn hk hk' hc (Nat.le_pow_clog (by decide) _)⟩
  apply le_trans _ (Nat.le_ceil _)
  exact div_le_div_of_nonneg_right (by linarith) (binEntropy_pos hp hq).le


theorem choose_scale {a b : ℕ} (hn : 9 ≤ n) (hw : n/2 ≤ (a+b).choose a) :
    0 < a+b ∧ L n - log 3 ≤ log ((a+b).choose a) ∧
      L n ≤ 2 * log 2 * (a+b:ℝ) ∧ R n ≤ log (a+b:ℝ) + log (2 * log 2) := by
  have hp := Nat.choose_le_two_pow (a+b) a
  have hd : 0 < a+b := by
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he,pow_zero] at hp
    rw [Nat.eq_zero_of_le_zero he] at hw
    omega
  have hn' : (9:ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (0:ℝ) < n := by linarith
  have h2 : (0:ℝ) < (a+b).choose a := by exact_mod_cast (show 0 < (a+b).choose a by omega)
  have ht := log_le_log h1 (show (n:ℝ) ≤ 3 * ((a+b).choose a:ℝ) by
    exact_mod_cast (show n ≤ 3 * (a+b).choose a by omega))
  rw [log_mul (by norm_num) h2.ne'] at ht
  have ht' := log_le_log h2 (show ((a+b).choose a:ℝ) ≤ 2^(a+b) by exact_mod_cast hp)
  rw [log_pow,Nat.cast_add] at ht'
  have hh := log_le_log (by norm_num : (0:ℝ) < 3^2) (show (3:ℝ)^2 ≤ n by linarith)
  rw [log_pow,Nat.cast_ofNat] at hh
  have hx : L n ≤ 2 * log 2 * (a+b:ℝ) := by unfold L; linarith
  have h := log_le_log (show 0 < L n from log_pos (by linarith)) hx
  rw [log_mul (by have := log_pos (by norm_num : (1:ℝ) < 2); positivity)
    (by exact_mod_cast hd.ne')] at h
  exact ⟨hd,by unfold L; linarith,hx,by unfold R; linarith⟩

def corr (p : ℝ) := atomConst p + log 3 + log (2 * log 2)/2

theorem correction {a b : ℕ} (hp : 0 < p) (hq : p < 1)
    (hn : 9 ≤ n) (hw : n/2 ≤ (a+b).choose a) :
    a*log p + b*log (1-p) ≤ -L n - R n / 2 + corr p := by
  obtain ⟨hd,h₁,_,h₂⟩ := choose_scale hn hw
  unfold corr
  linarith only [h₁,h₂,atom_le hp hq hd]

theorem sample_lower {t : ℕ} {P : Law} (hn : 9 ≤ n) (ht : t ∈ sizes P n) :
    L n + R n / 2 - corr 2⁻¹ ≤ t * log 2 := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨s,hs,w⟩ := ht
  obtain ⟨a,b,h,hw,_⟩ := Orders.witness (by omega) hs w
  have he := correction (by norm_num : (0:ℝ) < 2⁻¹) (by norm_num) hn hw
  rw [show (1:ℝ)-2⁻¹=2⁻¹ by norm_num,log_inv] at he
  linarith [mul_le_mul_of_nonneg_right (show (a:ℝ)+b ≤ t by exact_mod_cast h.le)
    (log_pos (by norm_num : (1:ℝ)<2)).le]

end ATG.B.Scale
