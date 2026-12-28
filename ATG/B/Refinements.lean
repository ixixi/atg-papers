module

public import ATG.B.Budget
public import ATG.B.Nine

/-! Equal endpoint masses, finite comparisons and the power-law form. -/
@[expose] public section
noncomputable section
namespace ATG.B.Scale
open Real Filter Atoms Crown
open scoped goldenRatio Topology

variable (P : Law) {n t : ℕ} {s : ℝ}

theorem power_bounds :
    ∀ᶠ n : ℕ in atTop,
      (n:ℝ) ^ rate P * (L n) ^ (-K P (tilt P (rho P))) ≤ best P n ∧
      best P n ≤ exp (constant P (rho P)) * (n:ℝ)^rate P * (L n)^(-(1/(2*rho P))) := by
  filter_upwards [bounds P,largeL.eventually (eventually_gt_atTop 0),eventually_gt_atTop 0]
    with n h hx hn
  have hn' : (0:ℝ) < n := by positivity
  have := h.1
  constructor
  · apply (log_le_log_iff (by positivity) h.1).mp
    rw [log_mul (by positivity) (by positivity),log_rpow hn',log_rpow hx,neg_mul,← sub_eq_add_neg]
    exact h.2.1
  apply (log_le_log_iff h.1 (by positivity)).mp
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_rpow hn',log_rpow hx,log_exp]
  apply h.2.2.trans_eq
  unfold R L
  ring

theorem symmetric_win [NeZero n] (hn : 3 ≤ n) (hs : 0 < s) (w : Win P n t s)
    (he : P.x = P.y) (hz : P.z ≤ P.x) :
    s ≤ (2*n:ℝ)* (P.x^(t-1)*P.z) := by
  obtain ⟨S,T,h,hm⟩ := win_upper hs w
  have hc := strict_inc hn h 0
  have ht := Finset.card_le_univ (T 0)
  rw [Fintype.card_fin] at ht
  apply (hm 0).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  let a := (S 0).card
  let b := t-(T 0).card
  have he' : a+b < t := by unfold a b; omega
  change mass P t a b ≤ _
  rw [mass,← he,← pow_add,show t-a-b=t-1-(a+b)+1 by omega,pow_succ,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ P.hz.le
  apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ P.hz.le hz _)
    (pow_nonneg P.hx.le (a+b)))
  rw [← pow_add,Nat.add_sub_of_le (by omega : a+b ≤ t-1)]

theorem symmetric_nine (he : P.x = P.y) (hz : P.z ≤ P.x) :
    best P 64 = 128*(P.x^8*P.z) := by
  have h := nine_works P
  rw [← he,← pow_add] at h
  apply le_antisymm _ (win_le_best h)
  apply csSup_le (show {s | ∃ t, Win P 64 t s}.Nonempty from ⟨_,9,h⟩)
  rintro s ⟨t,w⟩
  rcases le_or_gt s 0 with hs|hs
  · have := P.hx
    have := P.hz
    exact hs.trans (by positivity)
  have hm := (min_nine P).2 (show t ∈ sizes P 64 from ⟨s,hs,w⟩)
  apply (symmetric_win P (by decide) hs w he hz).trans
  rw [show (2:ℝ)*↑(64:ℕ) = 128 by norm_num]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one P.hx.le (px P).le (by omega)) P.hz.le) (by norm_num)

theorem sym_rate (he : P.x = P.y) : rate P = 1 + log P.x / log 2 := by
  have hf : tilt P (rho P) = 2⁻¹ := by
    have hx := (rpow_pos_of_pos P.hx (rho P)).ne'
    unfold tilt Z
    rw [← he]
    field_simp
    ring
  rw [← rho_power,hf,power,cost,← he,binEntropy_two_inv]
  ring

theorem golden_rate : rate golden = 1 - 2*log φ/log 2 := by
  rw [sym_rate golden (by rfl)]
  dsimp only [golden]
  rw [log_pow,log_inv]
  push_cast
  ring

theorem numeric :
    0.013691295 < best golden 64 ∧ best golden 64 < 0.013691305 ∧
    17.94 < φ^6 ∧ φ^6 < 17.95 ∧ best golden 64 = φ^6 * (128 * φ⁻¹^25) := by
  rw [golden_nine]
  have h := inv_pos.mpr goldenRatio_pos
  have hl : 0.6180339887 < φ⁻¹ := by nlinarith [inv_phi_sum]
  have hu : φ⁻¹ < 0.6180339888 := by nlinarith [inv_phi_sum]
  have hl' : 1.618033 < φ := by nlinarith [goldenRatio_sq,goldenRatio_pos]
  have hu' : φ < 1.618035 := by nlinarith [goldenRatio_sq]
  refine ⟨lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by norm_num) hl.le _) (by norm_num)),lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h.le hu.le _) (by norm_num)) ?_,
    lt_of_lt_of_le ?_ (pow_le_pow_left₀ (by norm_num) hl'.le _),
    lt_of_le_of_lt (pow_le_pow_left₀ goldenRatio_pos.le hu'.le _) ?_,?_⟩
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · have := goldenRatio_ne_zero
    rw [show 25 = 6+19 by decide,pow_add,inv_pow]
    field_simp

theorem compare_unit :
    let a := 128 * φ⁻¹^129
    let b := 128 * φ⁻¹^25
    b/12 = (16/3 * φ^104)*(a/64) ∧
      best golden 64 / 9 = (64/9 * φ^110)*(a/64) ∧
      a/64 < b/12 ∧ b/12 < best golden 64 / 9 := by
  dsimp only
  have hp := goldenRatio_ne_zero
  have h : 1 < φ := one_lt_goldenRatio
  have h1 : 128 * φ⁻¹^25 / 12 = (16/3 * φ^104)*(128 * φ⁻¹^129 / 64) := by
    rw [show (129:ℕ) = 104+25 by decide,pow_add,inv_pow]
    field_simp
    ring
  have h2 : best golden 64 / 9 = (64/9 * φ^110)*(128 * φ⁻¹^129 / 64) := by
    rw [golden_nine,show (129:ℕ) = 110+19 by decide,pow_add,inv_pow]
    field_simp
  refine ⟨h1,h2,?_,?_⟩
  · rw [h1]
    apply lt_mul_of_one_lt_left (by have := goldenRatio_pos; positivity)
    linarith [one_le_pow₀ h.le (n := 104)]
  rw [numeric.2.2.2.2]
  have h3 := mul_lt_mul_of_pos_right numeric.2.2.1
    (show 0 < 128 * φ⁻¹^25 by have := goldenRatio_pos; positivity)
  have := pow_pos (inv_pos.mpr goldenRatio_pos) 25
  linarith

theorem per_sample {s v F H : ℝ} (ht : 0 < t)
    (hF : s*v ≤ F) (hH : F ≤ t*H) : s/t*v ≤ H := by
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_comm H]
  exact hF.trans hH

theorem width_pos {p : ℝ} (hp : 0 < p) (hq : p < 1) : 0 < width p :=
  add_pos (posM hp hq) (mul_pos (by norm_num) posD)

theorem phase {c : ℝ} (hc : c ≤ 1/log 2) :
    ∀ᶠ n in atTop, ∀ t ∈ sizes P n, c * L n < t := by
  have hl := log_pos (by norm_num : (1:ℝ) < 2)
  filter_upwards [eventually_ge_atTop 9,largeL.eventually (eventually_gt_atTop 0),
    largeR.eventually (eventually_gt_atTop (2*corr 2⁻¹))] with n hn hx hy
  intro t ht
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right hc hx.le)
  rw [one_div,inv_mul_eq_div,div_lt_iff₀ hl]
  linarith [sample_lower hn ht]

theorem count_bounds {p : ℝ} (hp : 0 < p) (hq : p < 1) :
    ∀ᶠ n in atTop, let m := blocks p n
                   let k := weight p m
                   let r := extra m
                   ((m:ℝ)*p-1 ≤ (↑(k+r:ℕ):ℝ) ∧ (↑(k+r:ℕ):ℝ) ≤ m*p+D*R n) ∧
                   ((m:ℝ)*(1-p)-1 ≤ (↑(m-k-1+4*r:ℕ):ℝ) ∧
                    (↑(m-k-1+4*r:ℕ):ℝ) ≤ m*(1-p)+4*D*R n) ∧
                   (↑(m+6*r-(k+r)-(m-k-1+4*r):ℕ):ℝ) = 1+r ∧
                   (1:ℝ)+r ≤ (1+D)*R n := by
  filter_upwards [construction hp hq] with n h
  obtain ⟨_,_,hR,_,_,hd,hk,_⟩ := h
  let m := blocks p n
  let k := weight p m
  let r := extra m
  have hk' : k < m := hk
  have ht : (k:ℝ) ≤ m*p := Nat.floor_le (by positivity)
  have hu : (m:ℝ)*p < k+1 := Nat.lt_floor_add_one _
  have hr : (r:ℝ) ≤ D*R n := hd
  have hr' : (0:ℝ) ≤ r := by positivity
  change ((m:ℝ)*p-1 ≤ (↑(k+r:ℕ):ℝ) ∧ (↑(k+r:ℕ):ℝ) ≤ m*p+D*R n) ∧
    ((m:ℝ)*(1-p)-1 ≤ (↑(m-k-1+4*r:ℕ):ℝ) ∧
      (↑(m-k-1+4*r:ℕ):ℝ) ≤ m*(1-p)+4*D*R n) ∧
    (↑(m+6*r-(k+r)-(m-k-1+4*r):ℕ):ℝ) = 1+r ∧ (1:ℝ)+r ≤ (1+D)*R n
  rw [show m+6*r-(k+r)-(m-k-1+4*r) = 1+r by omega,
    Nat.cast_add (m-k-1),Nat.cast_sub (by omega : 1 ≤ m-k),Nat.cast_sub hk'.le]
  push_cast
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,rfl,by linarith⟩

end ATG.B.Scale
