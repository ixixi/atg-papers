module

public import ATG.Graphs.Loss
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! An exponential test with a variance correction for the density of each row. -/

@[expose] public section
noncomputable section
namespace ATG.Graphs

open ATG.A ATG.Types Filter Topology Real Finset Equiv
open scoped Classical

variable {A : Type} [Fintype A] {p : A → ℝ} {s t x y : ℝ}

theorem exponential_test (hp : p ∈ laws A) (z : A → ℝ) :
    (∑ a, p a * z a) - (∑ a, flat A a * (exp (z a)-1)) ≤ relative p := by
  have : Nonempty A := laws_nonempty hp
  have h (a : A) : p a * (1+z a) - flat A a * exp (z a) ≤
      p a * (log (p a) - log (flat A a)) := by
    have hy := flat_pos a
    have ht := negMulLog_le (hp.1 a) (mul_pos hy (exp_pos (z a))).le
      (fun he => False.elim ((mul_pos hy (exp_pos (z a))).ne' he))
    rw [negMulLog_eq_neg,log_mul hy.ne' (exp_pos _).ne',log_exp] at ht
    linarith
  have hh := sum_le_sum (s:=univ) fun a _ => h a
  simp only [mul_add,mul_one,sum_sub_distrib,sum_add_distrib,hp.2] at hh
  rw [relative_sum hp]
  simp only [mul_sub,mul_one,sum_sub_distrib,(flat_law (E:=A)).2]
  simp only [mul_sub,sum_sub_distrib] at hh
  linarith

theorem exponential_remainder (hs : 0 ≤ s) (hs' : s ≤ 1) (ht : s ≤ 1-t) :
    s * (exp t - 1 - t) ≤ t^2 / 2 := by
  let g := fun u : ℝ => s * (exp u - 1 - u) - u^2 / 2
  have hg (u : ℝ) : HasDerivAt g (s*(exp u - 1) - u) u := by
    unfold g
    convert ((((Real.hasDerivAt_exp u).sub_const 1).sub (hasDerivAt_id' u)).const_mul s).sub
      (((hasDerivAt_id' u).pow 2).div_const 2) using 1
    ring
  have hc : Continuous g := continuous_iff_continuousAt.mpr (fun u => (hg u).continuousAt)
  have hz : g 0 = 0 := by simp [g]
  suffices g t ≤ g 0 by rw [hz] at this; exact sub_nonpos.mp this
  rcases le_total t 0 with h|h
  · have hm : MonotoneOn g (Set.Icc t 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc t 0) hc.continuousOn
        (fun u _ => (hg u).differentiableAt.differentiableWithinAt)
      intro u hu
      rw [(hg u).deriv]
      have hu' : u ≤ 0 := (interior_subset hu).2
      nlinarith [mul_le_mul_of_nonneg_left (add_one_le_exp u) hs]
    exact hm ⟨le_rfl,h⟩ ⟨h,le_rfl⟩ h
  have hm : AntitoneOn g (Set.Icc 0 t) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 t) hc.continuousOn
      (fun u _ => (hg u).differentiableAt.differentiableWithinAt)
    intro u hu
    rw [(hg u).deriv]
    obtain ⟨hu₁,hu₂⟩ := interior_subset hu
    have h₁ := mul_le_mul_of_nonneg_right (add_one_le_exp (-u)) (exp_pos u).le
    rw [← exp_add,neg_add_cancel,exp_zero] at h₁
    have h₂ : 0 ≤ exp u - 1 := by linarith [add_one_le_exp u]
    linarith only [h₁,mul_le_mul_of_nonneg_right (show s ≤ 1-u by linarith) h₂]
  exact hm ⟨le_rfl,h⟩ ⟨h,le_rfl⟩ h

theorem dual_pair {d r u v b : ℝ} (hd : d ∈ Set.Ico (0:ℝ) 1)
    (hr : r ∈ Set.Icc (0:ℝ) 1) (hu : 0 ≤ u) (hv : v * (1-d) = u * (1-r))
    (hb : b ∈ Set.Icc (0:ℝ) 1) :
    b*(1-b)/(2*(1-d)) * (u*(r-d)^2) ≤
      -(1-b)*(u*(exp (-b*(r-d))-1)) - b*(v*(exp ((1-b)*(r-d))-1)) := by
  have h₁ := exponential_remainder (s:=1-d) (t:=-b*(r-d)) (by linarith [hd.2])
    (by linarith [hd.1]) (by nlinarith [hb.1,hb.2,hr.1,hd.1])
  have h₂ := exponential_remainder (s:=1-r) (t:=(1-b)*(r-d)) (by linarith [hr.2])
    (by linarith [hr.1]) (by nlinarith [hb.1,hb.2,hr.1,hd.1])
  have hh := add_le_add (mul_le_mul_of_nonneg_left h₁
    (mul_nonneg hu (sub_nonneg.mpr hb.2))) (mul_le_mul_of_nonneg_left h₂ (mul_nonneg hu hb.1))
  rw [div_mul_eq_mul_div,div_le_iff₀ (by linarith [hd.2] : 0 < 2*(1-d))]
  have he := congrArg (fun z => z * (b * (exp ((1-b)*(r-d))-1))) hv
  linarith only [hh,he]

end ATG.Graphs
