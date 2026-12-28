module

public import ATG.B.Spacing

/-! Uniform lattice gaps force recurrent jumps on the constant-factor scale. -/
@[expose] public section
noncomputable section
namespace ATG.B.Peaks
open Real Filter Scale Sharp Crown
open scoped Topology

variable {s : ℕ → ℝ} {h f r A B : ℝ}

def normalized (s : ℕ → ℝ) (f r : ℝ) (n : ℕ) := s n / ((n:ℝ)^f * (L n)^(-(1/(2*r))))

def oscillates (v : ℕ → ℝ) (h : ℝ) : Prop :=
  0 < liminf v atTop ∧ exp h ≤ limsup v atTop / liminf v atTop ∧
  (∀ a : ℝ, ¬ Tendsto v atTop (𝓝 a)) ∧
  ∀ ε : ℝ, 0 < ε → ∃ᶠ n in atTop, exp (h-ε)*v (n+1) < v n

theorem falling (hs : ∀ᶠ n in atTop, 0 < s n ∧ s n ≤ 1) :
    ∃ᶠ n in atTop, 0 < code n (s n) - code (n+1) (s (n+1)) := by
  by_contra h
  obtain ⟨N,hN⟩ := eventually_atTop.mp (not_frequently.mp h)
  have hle : ∀ n, N ≤ n → code N (s N) ≤ code n (s n) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih => exact ih.trans (sub_nonpos.mp (le_of_not_gt (hN n hn)))
  obtain ⟨n,⟨⟨h₁,h₂⟩,hn⟩,hl⟩ := ((hs.and (eventually_ge_atTop N)).and
    (largeL.eventually (eventually_gt_atTop (-log 2-code N (s N))))).exists
  have he := hle n hn
  unfold code at he hl
  linarith only [he,hl,log_nonpos h₁.le h₂]

theorem log_normalized {n : ℕ} (hn : 0 < n) (hx : 0 < L n) (hs : 0 < s n) :
    log (normalized s f r n) = code n (s n) + log 2 + (1-f)*L n + 1/(2*r)*R n := by
  rw [normalized,log_div hs.ne' (by positivity),log_mul (by positivity) (by positivity),
    log_rpow (by positivity),log_rpow hx]
  unfold R L code
  unfold L
  ring

theorem jumps (f r : ℝ) (hs : ∀ᶠ n in atTop, 0 < s n ∧ s n ≤ 1) (hg : gap s h) (ε : ℝ)
    (hε : 0 < ε) : ∃ᶠ n in atTop,
      exp (h-ε)*normalized s f r (n+1) < normalized s f r n := by
  have hd : Tendsto (fun n : ℕ => (1-f)*(L (n+1)-L n) + 1/(2*r)*(R (n+1)-R n))
      atTop (𝓝 0) := by
    simpa only [Pi.add_def,mul_zero,add_zero] using
      (deltaL.const_mul (1-f)).add (deltaR.const_mul (1/(2*r)))
  have hp : ∀ᶠ n in atTop, 0 < s n ∧ 0 < n ∧ 0 < L n := by
    filter_upwards [hs,eventually_gt_atTop 0,largeL.eventually (eventually_gt_atTop 0)]
      with n h₁ h₂ h₃
    exact ⟨h₁.1,h₂,h₃⟩
  apply (falling hs).mp
  filter_upwards [hp,(tendsto_add_atTop_nat 1).eventually hp,hg,
    hd.eventually (gt_mem_nhds hε)] with n hn hm he hl
  intro hf
  have hv : 0 < normalized s f r n := by
    have ⟨a,b,c⟩ := hn
    unfold normalized
    positivity
  have hw : 0 < normalized s f r (n+1) := by
    have ⟨a,b,c⟩ := hm
    unfold normalized
    positivity
  rw [←log_lt_log_iff (by positivity) hv,log_mul (exp_pos _).ne' hw.ne',log_exp,
    log_normalized hm.2.1 hm.2.2 hm.1,log_normalized hn.2.1 hn.2.2 hn.1]
  linarith only [he hf,hl]

theorem spread {v : ℕ → ℝ} (hh : 0 < h) (ha : 0 < A)
    (hb : ∀ᶠ n in atTop, A ≤ v n ∧ v n ≤ B)
    (hj : ∀ ε : ℝ, 0 < ε → ∃ᶠ n in atTop, exp (h-ε)*v (n+1) < v n) : oscillates v h := by
  let i := liminf v atTop
  let u := limsup v atTop
  have h₁ := isBoundedUnder_of_eventually_le (hb.mono fun _ hn => hn.2)
  have h₂ := isBoundedUnder_of_eventually_ge (hb.mono fun _ hn => hn.1)
  have hi : 0 < i := ha.trans_le (le_liminf_of_le h₁.isCoboundedUnder_ge (hb.mono fun _ hn => hn.1))
  have hu : 0 < u := hi.trans_le (liminf_le_limsup h₁ h₂)
  have hr : exp h ≤ u / i := by
    by_contra! hlt
    have he := log_lt_log (div_pos hu hi) hlt
    rw [log_div hu.ne' hi.ne',log_exp] at he
    let ε := (h-log u+log i)/3
    have hε : 0 < ε := by unfold ε; linarith only [he]
    have hm := eventually_lt_of_lt_liminf (u:=v) (f:=atTop)
      (show exp (log i-ε) < i from (lt_log_iff_exp_lt hi).mp (by linarith only [hε])) h₂
    have hn := eventually_lt_of_limsup_lt (u:=v) (f:=atTop)
      (show u < exp (log u+ε) from (log_lt_iff_lt_exp hu).mp (by linarith only [hε])) h₁
    obtain ⟨n,hj',hl,hu'⟩ := ((hj ε hε).and_eventually
      (((tendsto_add_atTop_nat 1).eventually hm).and hn)).exists
    have hz := (mul_lt_mul_of_pos_left hl (exp_pos (h-ε))).trans (hj'.trans hu')
    rw [←exp_add,exp_lt_exp] at hz
    unfold ε at hz
    linarith only [hz]
  refine ⟨hi,hr,?_,hj⟩
  intro a h
  have he : u = i := h.limsup_eq.trans h.liminf_eq.symm
  rw [he,div_self hi.ne'] at hr
  exact (one_lt_exp_iff.mpr hh).not_ge hr

theorem recurrent (hh : 0 < h) (hg : gap s h) (ha : 0 < A)
    (hb : ∀ᶠ n in atTop, (0 < s n ∧ s n ≤ 1) ∧
      A*((n:ℝ)^f * (L n)^(-(1/(2*r)))) ≤ s n ∧
      s n ≤ B*((n:ℝ)^f * (L n)^(-(1/(2*r))))) :
    oscillates (normalized s f r) h := by
  apply spread (B:=B) hh ha _ (jumps f r (hb.mono fun _ hn => hn.1) hg)
  filter_upwards [hb,eventually_gt_atTop 0,largeL.eventually (eventually_gt_atTop 0)]
    with n hn h₁ h₂
  unfold normalized
  exact ⟨(le_div_iff₀ (by positivity)).mpr hn.2.1,(div_le_iff₀ (by positivity)).mpr hn.2.2⟩

end ATG.B.Peaks
