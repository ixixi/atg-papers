module

public import ATG.B.Attainment

/-! A uniformly bounded integer shift in the exact logarithm of optimal success. -/
@[expose] public section
noncomputable section
namespace ATG.B.Peaks
open Real Filter Scale Sharp Crown
open scoped Topology

variable (P : Law) {n t : ℕ} {s r K b : ℝ}

/-- A zero coefficient allows either exponent, so use the diagonal one. -/
theorem match_factor {u a : ℕ} {d : ℝ} (ha : (a:ℝ)*d ≤ u*d) (hb : ((u:ℝ)-a)*d ≤ K) :
    ∃ a' : ℕ, (a':ℝ)*d = a*d ∧ |(u:ℝ)-a'| ≤ K/|d| := by
  by_cases he : d = 0
  · exact ⟨u,by simp [he],by simp [he]⟩
  refine ⟨a,rfl,?_⟩
  rw [le_div_iff₀ (abs_pos.mpr he),←abs_mul,abs_of_nonneg (by linarith only [ha])]
  exact hb

def penalty (r K : ℝ) := K + r * log 2 + corr (Scale.tilt P r)

def radius (r K : ℝ) :=
  penalty P r K / (log (Z P r) - r*log P.z) +
    (penalty P r K/r) / |log P.x-log P.z| + (penalty P r K/r) / |log P.y-log P.z|

def code (n : ℕ) (s : ℝ) := log s - log 2 - L n

def encoded (n t : ℕ) (s J : ℝ) : Prop :=
  ∃ a b : ℕ, ∃ j : ℤ, |(j:ℝ)| ≤ J ∧ (j:ℝ) = t - (a:ℝ) - b ∧
    code n s = a*log P.x + b*log P.y + j*log P.z

theorem bounded_shift (hn : 9 ≤ n) (hs : 0 < s) (hw : Win P n t s)
    (hopt : ∀ v, Win P n t v → v ≤ s) (hr : 0 < r) (hz : 1 ≤ Z P r)
    (ht : 0 ≤ (b-t)*log (Z P r)) (hl : score P n r b - K ≤ r*log s) :
    (b-t)*log (Z P r) ≤ penalty P r K ∧ encoded P n t s (radius P r K) := by
  obtain ⟨a,d,u,v,hu,hd,ha,hd',he⟩ := optimal P (by omega) hs hw hopt
  let D := log (Z P r) - r*log P.z
  have hD : 0 < D := sub_pos.mpr
    ((mul_neg_of_pos_of_neg hr (log_neg P.hz (pz P))).trans_le (log_nonneg hz))
  have h₀ : 0 ≤ ((t:ℝ)-u-v) := by
    rw [sub_nonneg,le_sub_iff_add_le,add_comm]
    exact_mod_cast hu.le
  let x := log P.x-log P.z
  let y := log P.y-log P.z
  let X := ((u:ℝ)-a)*x
  let Y := ((v:ℝ)-d)*y
  have hX : 0 ≤ X := by unfold X x; linarith only [ha]
  have hY : 0 ≤ Y := by unfold Y y; linarith only [hd']
  have bound : (b-t)*log (Z P r) + ((t:ℝ)-u-v)*D + r*(X+Y) ≤ penalty P r K := by
    have hc := correction (tilt_pos P r) (tilt_lt P r) hn hd
    rw [(log_tilt P r).1,(log_tilt P r).2] at hc
    unfold score at hl
    rw [he] at hl
    unfold penalty D X Y x y
    linarith only [hc,hl]
  have h₁ := mul_nonneg h₀ hD.le
  have h₂ := mul_nonneg hr.le hX
  have h₃ := mul_nonneg hr.le hY
  have hX' : X ≤ penalty P r K / r := (le_div_iff₀ hr).mpr (by linarith only [bound,h₁,h₃,ht])
  have hY' : Y ≤ penalty P r K / r := (le_div_iff₀ hr).mpr (by linarith only [bound,h₁,h₂,ht])
  have hJ : (t:ℝ)-u-v ≤ penalty P r K / D :=
    (le_div_iff₀ hD).mpr (by linarith only [bound,h₂,h₃,ht])
  obtain ⟨a',ha₁,ha₂⟩ := match_factor ha hX'
  obtain ⟨d',hd₁,hd₂⟩ := match_factor hd' hY'
  refine ⟨by linarith only [bound,h₁,h₂,h₃],a',d',(t:ℤ)-a'-d',?_,by push_cast; rfl,?_⟩
  · push_cast
    unfold radius
    unfold D at hJ
    obtain ⟨u₁,u₂⟩ := abs_le.mp ha₂
    obtain ⟨v₁,v₂⟩ := abs_le.mp hd₂
    exact abs_le.mpr ⟨by linarith only [hJ,h₀,u₁,u₂,v₁,v₂],by linarith only [hJ,u₂,v₂]⟩
  unfold code
  push_cast
  linarith only [he,ha₁,hd₁]

theorem free_codes :
    ∃ J : ℝ, ∀ᶠ n in atTop, ∃ t, encoded P n t (best P n) J := by
  have hr := (root P).1
  have hz := (root P).2.2
  obtain ⟨_,K,h⟩ := fixed_lower P Dense.layers hr hz
  refine ⟨radius P (rho P) K,?_⟩
  filter_upwards [h,eventually_ge_atTop 9] with n hs hn
  obtain ⟨t,hopt⟩ := maximum P (by omega : 3 ≤ n)
  obtain ⟨_,s,hsel,_,hl⟩ := hs
  have hu := win_le_best hsel.2.1
  have hb := hl.trans (mul_le_mul_of_nonneg_left (log_le_log hsel.1 hu) hr.le)
  exact ⟨t,(bounded_shift P hn (hsel.1.trans_le hu) hopt (fun _ h => win_le_best h)
    hr hz.ge (by simp [hz]) hb).2⟩

theorem capped_codes (hc : 1/log 2 < b) (hr : tight P b r) :
    ∃ J M : ℝ, ∀ᶠ n in atTop, ∃ t : ℕ, (t:ℝ) ≤ b * L n ∧
      (b*L n - t)*log (Z P r) ≤ M ∧ encoded P n t (capped P b n) J := by
  obtain ⟨K,h⟩ := budget_lower P Dense.layers hc hr
  refine ⟨radius P r K,penalty P r K,?_⟩
  filter_upwards [h,eventually_ge_atTop 9] with n hs hn
  obtain ⟨_,s,ht,hsel,hl⟩ := hs
  obtain ⟨t,ht',hopt⟩ := attained P (fun j => (j:ℝ) ≤ b*L n) hsel.1 ht hsel.2.1
  have upper (u : ℕ) (v : ℝ) (hs' : (u:ℝ) ≤ b * L n) (hw : Win P n u v) : v ≤ capped P b n :=
    le_csSup ⟨1,by rintro _ ⟨_,_,h'⟩; exact (win_bounds h').2⟩ ⟨u,hs',hw⟩
  have hu := upper _ _ ht hsel.2.1
  have hb := hl.trans (mul_le_mul_of_nonneg_left (log_le_log hsel.1 hu) hr.1.le)
  exact ⟨t,ht',bounded_shift P hn (hsel.1.trans_le hu) hopt (fun v => upper _ v ht')
    hr.1 hr.2.1 (mul_nonneg (sub_nonneg.mpr ht') (log_nonneg hr.2.1)) hb⟩

end ATG.B.Peaks
