module

public import ATG.B.Oscillation
public import ATG.B.Nine

/-! Failure of a leading constant for optimal cycle filtering. -/
@[expose] public section
noncomputable section
namespace ATG.B.Peaks
open Real Filter Scale Sharp Crown
open scoped Topology goldenRatio

variable (P : Law) {c r h : ℝ}

def free (n : ℕ) := normalized (best P) (rate P) (rho P) n

def budgeted (c r : ℝ) (n : ℕ) := normalized (capped P c) (exponent P c r) r n

theorem free_gap (hh : 0 < h) (hg : gap (best P) h) : oscillates (free P) h := by
  obtain ⟨A,B,ha,_,he⟩ := Sharp.unrestricted P
  apply recurrent (B:=B) hh hg ha
  filter_upwards [he,eventually_ge_atTop 3] with n hn h3
  obtain ⟨_,hw⟩ := maximum P h3
  exact ⟨⟨hn.1,(win_bounds hw).2⟩,hn.2.1,hn.2.2.1⟩

theorem capped_gap (hc : 1/log 2 < c) (hr : tight P c r)
    (hh : 0 < h) (hg : gap (capped P c) h) : oscillates (budgeted P c r) h := by
  obtain ⟨A,B,ha,_,he⟩ := Sharp.budget P hc hr
  apply recurrent (B:=B) hh hg ha
  filter_upwards [he] with n hn
  obtain ⟨_,_,ht,hs,_⟩ := hn.2.2.2
  obtain ⟨_,_,hw⟩ := attained P (fun j => (j:ℝ) ≤ c*L n) hs.1 ht hs.2.1
  exact ⟨⟨hn.1,(win_bounds hw).2⟩,hn.2.1,hn.2.2.1⟩

theorem rational_free (hs : ∃ q : ℚ, log P.x/log P.y = (q:ℝ)) :
    ∃ h, 0 < h ∧ oscillates (free P) h := by
  obtain ⟨_,he⟩ := free_codes P
  obtain ⟨h,hh,hg⟩ := rational_gap P hs he
  exact ⟨h,hh,free_gap P hh hg⟩

theorem rational_budget (hc : 1/log 2 < c) (hr : tight P c r)
    (hs : ∃ q : ℚ, log P.x/log P.y = (q:ℝ)) :
    ∃ h, 0 < h ∧ oscillates (budgeted P c r) h := by
  obtain ⟨_,_,he⟩ := capped_codes P hc hr
  obtain ⟨h,hh,hg⟩ := rational_gap P hs
    (he.mono fun _ ⟨t,_,_,hw⟩ => ⟨t,hw⟩)
  exact ⟨h,hh,capped_gap P hc hr hh hg⟩

theorem binding (hc : 1/log 2 < c) (hr : tight P c r)
    (ht : binEntropy (Scale.tilt P (rho P)) < 1/c) :
    ∃ h, 0 < h ∧ oscillates (budgeted P c r) h := by
  obtain ⟨h,hh,hg⟩ := binding_gap P hc hr ht
  exact ⟨h,hh,capped_gap P hc hr hh hg⟩

def mesh (h : ℝ) : Prop := (∃ a : ℤ, log P.x = a*h) ∧
  (∃ b : ℤ, log P.y = b*h) ∧ ∃ j : ℤ, log P.z = j*h

theorem lattice_law (hh : 0 < h) (hm : mesh P h) :
    oscillates (free P) h ∧ ∀ c r, 1/log 2 < c → tight P c r → oscillates (budgeted P c r) h := by
  obtain ⟨_,he⟩ := free_codes P
  refine ⟨free_gap P hh (lattice P hh hm.1 hm.2.1 hm.2.2 he),?_⟩
  intro c r hc hr
  obtain ⟨_,_,he⟩ := capped_codes P hc hr
  exact capped_gap P hc hr hh (lattice P hh hm.1 hm.2.1 hm.2.2
    (he.mono fun _ ⟨t,_,_,hw⟩ => ⟨t,hw⟩))

def equal : Law := ⟨1/3,1/3,1/3,by norm_num,by norm_num,by norm_num,by norm_num⟩

theorem examples :
    (0 < log 3 ∧ mesh equal (log 3) ∧ exp (log 3) = 3) ∧
    (0 < log φ ∧ mesh golden (log φ) ∧ exp (log φ) = φ) := by
  have he : ∃ a : ℤ, log (1/3) = a*log 3 := ⟨-1,by simp [one_div]⟩
  have hg (k : ℕ) : ∃ a : ℤ, log (φ⁻¹^k) = a*log φ :=
    ⟨-(k:ℤ),by rw [log_pow,log_inv]; push_cast; ring⟩
  exact ⟨⟨log_pos (by norm_num),⟨he,he,he⟩,exp_log (by norm_num)⟩,
    log_pos one_lt_goldenRatio,⟨hg 2,hg 2,hg 3⟩,exp_log goldenRatio_pos⟩

end ATG.B.Peaks
