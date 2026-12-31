module

public import ATG.A.CVZ.Spectral
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! One-sided variations of Shannon entropy. At a zero coordinate, a finite
linear minorant with arbitrary slope suffices. -/

@[expose] public section
noncomputable section
namespace ATG.A.CVZ
open Finset Real Filter Topology
open scoped Classical

def cost (M c : ℝ) := if c = 0 then M else -log c

def segment (c r t : ℝ) := c + t * (r-c)

def minorant (M c r t : ℝ) :=
  if c = 0 then (M-1) * segment c r t else negMulLog (segment c r t)

theorem minorant_zero (M c r : ℝ) : minorant M c r 0 = negMulLog c := by
  by_cases h : c = 0 <;> simp [minorant,segment,h]

theorem minorant_deriv (M c r : ℝ) :
    HasDerivAt (minorant M c r) ((cost M c - 1)*(r-c)) 0 := by
  have hs : HasDerivAt (segment c r) (r-c) 0 := by
    unfold segment
    simpa only [one_mul] using (((hasDerivAt_id' (0 : ℝ)).mul_const (r-c)).const_add c)
  unfold minorant
  by_cases h : c = 0
  · simpa only [minorant,cost,h,ite_true] using hs.const_mul (M-1)
  · have he : segment c r 0 = c := by simp [segment]
    have hd := (hasDerivAt_negMulLog (he.trans_ne h)).comp 0 hs
    simpa [minorant,cost,h,he,Function.comp_def] using hd

theorem minorant_le (M c : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), minorant M c r t ≤ negMulLog (segment c r t) := by
  by_cases h : c = 0
  · subst c
    have hh : Tendsto (segment 0 r) (𝓝[>] 0) (𝓝 0) := by
      have hs : Continuous (segment 0 r) := by unfold segment; fun_prop
      simpa [segment] using hs.continuousWithinAt (x := 0) (s := Set.Ioi 0) |>.tendsto
    filter_upwards [hh.eventually (gt_mem_nhds (exp_pos (1-M))), self_mem_nhdsWithin]
      with t ht ht'
    have ht0 : 0 < t := ht'
    simp only [minorant,ite_true,negMulLog_eq_neg]
    have hs : 0 ≤ segment 0 r t := by unfold segment; simp; positivity
    rcases hs.eq_or_lt with he|he
    · simp [← he]
    have hl := (log_lt_iff_lt_exp he).mpr ht
    nlinarith
  exact Eventually.of_forall fun _ => by simp [minorant,h]

variable {I : Type} [Fintype I] [DecidableEq I] {p : I → ℝ}

def point (j i : I) : ℝ := if j = i then 1 else 0

def towards (p : I → ℝ) (j : I) (t : ℝ) (i : I) := segment (p i) (point j i) t

def test (M : ℝ) (p : I → ℝ) (j : I) (t : ℝ) :=
  ∑ i, minorant M (p i) (point j i) t

theorem test_zero (M : ℝ) (p : I → ℝ) (j : I) : test M p j 0 = entropyNat p := by
  simp [test, minorant_zero, entropyNat, negMulLog_eq_neg, sum_neg_distrib]

theorem test_le (M : ℝ) (p : I → ℝ) (j : I) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), test M p j t ≤ entropyNat (towards p j t) := by
  have h : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i,
      minorant M (p i) (point j i) t ≤ negMulLog (towards p j t i) :=
    eventually_all.mpr fun i => minorant_le M (p i) (by unfold point; split <;> norm_num)
  filter_upwards [h] with t ht
  simpa [test,entropyNat,negMulLog_eq_neg,sum_neg_distrib] using
    (sum_le_sum (s := univ) fun i _ => ht i)

theorem test_deriv (M : ℝ) (hp : Prob p) (j : I) :
    HasDerivAt (test M p j) (cost M (p j) - entropyNat p) 0 := by
  have ht (i) : (cost M (p i) - 1) * p i = -(p i * log (p i)) - p i := by
    by_cases h : p i = 0
    · simp [h]
    simp [cost,h]
    ring
  have h := HasDerivAt.fun_sum (u := univ) (fun i _ => minorant_deriv M (p i) (point j i))
  simp only [mul_sub, sum_sub_distrib,ht,point,mul_ite,mul_one,mul_zero,
    Fintype.sum_ite_eq,sum_neg_distrib,hp.total] at h
  convert h using 1
  · rfl
  unfold entropyNat
  ring

theorem nonpos_right {f : ℝ → ℝ} {d : ℝ} (h : HasDerivAt f d 0)
    (hm : ∀ᶠ t in 𝓝[>] (0 : ℝ), f t ≤ f 0) : d ≤ 0 := by
  apply le_of_tendsto h.tendsto_slope_zero_right
  filter_upwards [hm, self_mem_nhdsWithin] with t ht ht'
  rw [zero_add,smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (le_of_lt (show 0 < t from ht')))
    (sub_nonpos.mpr ht)

end ATG.A.CVZ
