module

public import ATG.Graphs.Triangle

/-! Separate concavity after fixing the central mass of a path to one. -/

@[expose] public section
noncomputable section
namespace ATG.Graphs

open ATG.A ATG.Types ATG.B.Cycle Filter Topology Real Finset Equiv
open scoped Classical

variable {x y s t u v : ℝ} {f : Evaluation}

def pathLaw (s t : ℝ) := three (s/(1+s+t)) (t/(1+s+t))

def pathGain (f : Evaluation) (s t : ℝ) := (1+s+t) * gain f Prod.fst Prod.snd (pathLaw s t)

def pathRatio (f : Evaluation) (s t : ℝ) := pathGain f s t / (s*t)

def pathChannel (t : ℝ) (i j : Bool) :=
  if i then (if j then (0:ℝ) else 1) else (if j then t/(1+t) else 1/(1+t))

theorem path_sum_lt (hs : 0 ≤ s) (ht : 0 ≤ t) :
    s/(1+s+t) + t/(1+s+t) < 1 := by
  rw [← add_div,div_lt_iff₀ (by positivity)]
  linarith

theorem path_law (hs : 0 ≤ s) (ht : 0 ≤ t) :
    pathLaw s t ∈ laws (Bool × Bool) :=
  three_law (by positivity) (by positivity) (path_sum_lt hs ht).le

theorem path_channel (hs : 0 ≤ s) (ht : 0 ≤ t) :
    pathLaw s t ∈ channelLaws Prod.fst Prod.snd (pathChannel t) := by
  refine ⟨path_law hs ht,fun i j => ?_⟩
  rw [pathLaw,three_joint,three_fst]
  cases i <;> cases j <;> simp [pathChannel,three,cell] <;> field_simp <;> ring

theorem path_reverse (hf : Both f) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    pathGain (reverseSites f) t s = pathGain f s t := by
  unfold pathGain pathLaw
  rw [show 1+t+s = 1+s+t by ring]
  exact congrArg ((1+s+t) * ·) (three_reverse hf (by positivity) (by positivity)
    (path_sum_lt hs ht).le)

theorem path_nonneg (hf : Both f) (hs : 0 ≤ s) (ht : 0 ≤ t) : 0 ≤ pathGain f s t :=
  mul_nonneg (by positivity) (gain_nonneg hf _ _ (path_law hs ht))

theorem path_scale (hs : 0 ≤ s) (ht : 0 ≤ t) (i j : Bool) :
    (1+s+t) * pathLaw s t (i,j) = cell 1 s t i j := by
  cases i <;> cases j <;> simp [pathLaw,three,cell] <;> field_simp
  ring

theorem path_concave (hf : LocalRules f) (hm : Multiplicative f) (ht : 0 ≤ t) :
    ConcaveOn ℝ (Set.Ici 0) (fun s => pathGain f s t) := by
  refine ⟨convex_Ici _,?_⟩
  intro s hs u hu a b ha hb hab
  change 0 ≤ s at hs
  change 0 ≤ u at hu
  let v := a*s + b*u
  let w := 1+v+t
  have hv : 0 ≤ v := by unfold v; positivity
  have hw : 0 < w := by unfold w; positivity
  let α := a*(1+s+t)/w
  let β := b*(1+u+t)/w
  have hα : 0 ≤ α := by unfold α; positivity
  have hβ : 0 ≤ β := by unfold β; positivity
  have hsum : α+β = 1 := by
    unfold α β
    rw [← add_div,div_eq_iff hw.ne']
    unfold w v
    nlinarith [congrArg (· * t) hab]
  have he : α • pathLaw s t + β • pathLaw u t = pathLaw v t := by
    funext ⟨i,j⟩
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,α,β,div_mul_eq_mul_div,← add_div,mul_assoc]
    rw [path_scale hs ht,path_scale hu ht,div_eq_iff hw.ne',mul_comm (pathLaw v t _)]
    change _ = (1+v+t) * _
    rw [path_scale hv ht]
    cases i <;> cases j <;> simp [cell,hab,v]
    nlinarith
  have h := (channel_concave hf hm Prod.fst Prod.snd (pathChannel t)).2
    (path_channel hs ht) (path_channel hu ht) hα hβ hsum
  rw [he] at h
  apply (le_of_eq ?_).trans (mul_le_mul_of_nonneg_left h hw.le)
  simp only [pathGain,smul_eq_mul,α,β]
  field_simp


theorem path_ratio_bound (hf : Both f) (hs : 0 < s) (ht : 0 < t) :
    0 ≤ pathRatio f s t ∧ pathRatio f s t ≤ 1/2 := by
  refine ⟨div_nonneg (path_nonneg hf hs.le ht.le) (by positivity),?_⟩
  let w := 1+s+t
  have hw : 0 < w := by unfold w; positivity
  have hs' : 0 ≤ s/w := by positivity
  have ht' : 0 ≤ t/w := by positivity
  have he : 1-s/w-t/w = 1/w := by field_simp; unfold w; ring
  have hh := path_sum_lt hs.le ht.le
  have hi := three_info_bound hs' ht' hh
  rw [he] at hi
  have h := (three_bounds hf hs' ht' hh.le).2.trans (div_le_div_of_nonneg_right hi (by norm_num))
  rw [pathRatio,div_le_iff₀ (by positivity)]
  apply (mul_le_mul_of_nonneg_left h hw.le).trans
  field_simp
  exact le_rfl

theorem path_ratio_left (hf : Both f) (hs : 0 < s) (ht : 0 < t) (hu : 0 < u)
    (h : u ≤ s) : pathRatio f s t ≤ pathRatio f u t := by
  have ha : 0 ≤ u/s := by positivity
  have hb : 0 ≤ 1-u/s := sub_nonneg.mpr ((div_le_one hs).mpr h)
  have ht' := (path_concave hf.1.1 hf.1.2 ht.le).2
    (show s ∈ Set.Ici (0:ℝ) from hs.le) Set.self_mem_Ici ha hb (by ring)
  simp only [smul_eq_mul,mul_zero,add_zero,div_mul_cancel₀ _ hs.ne'] at ht'
  have hh := (le_add_of_nonneg_right (mul_nonneg hb
    (path_nonneg hf le_rfl ht.le))).trans ht'
  unfold pathRatio
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h₁ := (div_le_iff₀ hs).mp (by rwa [← div_mul_eq_mul_div] :
    u * pathGain f s t / s ≤ pathGain f u t)
  linarith only [mul_le_mul_of_nonneg_right h₁ ht.le]

theorem path_ratio_reverse (hf : Both f) (hs : 0 < s) (ht : 0 < t) :
    pathRatio (reverseSites f) t s = pathRatio f s t := by
  rw [pathRatio,pathRatio,path_reverse hf hs.le ht.le,mul_comm]

theorem path_ratio_mono (hf : Both f) (hs : 0 < s) (ht : 0 < t) (hu : 0 < u) (hv : 0 < v)
    (h : u ≤ s) (k : v ≤ t) : pathRatio f s t ≤ pathRatio f u v := by
  apply (path_ratio_left hf hs ht hu h).trans
  rw [← path_ratio_reverse hf hu ht,← path_ratio_reverse hf hu hv]
  exact path_ratio_left (both_reverse hf) ht hu hv k

end ATG.Graphs
