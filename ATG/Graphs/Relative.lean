module

public import ATG.Graphs.Sharp

/-! Entropy relative to the uniform law, with a quadratic test
from below and a chi-squared bound from above. -/

@[expose] public section
noncomputable section
namespace ATG.Graphs

open ATG.A ATG.Types Filter Topology Real Finset
open scoped Classical

variable {A : Type} [Fintype A] {p : A → ℝ} {s t x y : ℝ}

def relative (p : A → ℝ) := log (Fintype.card A) - entropy p

theorem relative_sum (hp : p ∈ laws A) :
    relative p = ∑ a, p a * (log (p a) - log (flat A a)) := by
  simp only [relative,entropy_eq,flat,log_inv,mul_sub,sum_sub_distrib,← sum_mul,hp.2]
  ring

theorem flat_pos [Nonempty A] (a : A) : 0 < flat A a := by
  unfold flat
  positivity

theorem tangent_test (hx : 0 ≤ x) (hy : 0 < y) (ht : t ≤ 1/4) :
    x*(1+t) - y*(1+t+t^2) ≤ x*(log x - log y) := by
  have ha : 0 < 1-t/2 := by linarith
  have hb : y/(1-t/2)^2 ≤ y*(1+t+t^2) := by
    rw [div_le_iff₀ (by positivity),mul_assoc]
    apply le_mul_of_one_le_right hy.le
    nlinarith [mul_nonneg (sq_nonneg t) (show 0 ≤ 1-3*t+t^2 by nlinarith)]
  have hh := negMulLog_le hx (show 0 ≤ y/(1-t/2)^2 by positivity)
    (fun he => False.elim ((show 0 < y/(1-t/2)^2 by positivity).ne' he))
  rw [negMulLog_eq_neg,log_div hy.ne' (by positivity),log_pow] at hh
  norm_num at hh
  linarith [mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos ha) hx]

theorem relative_test (hp : p ∈ laws A) (z : A → ℝ) (hz : ∀ a, z a ≤ 1/4) :
    (∑ a, p a * z a) - (∑ a, flat A a * (z a + (z a)^2)) ≤ relative p := by
  have : Nonempty A := laws_nonempty hp
  have h := sum_le_sum (s:=univ) fun a _ => tangent_test (hp.1 a) (flat_pos a) (hz a)
  simp only [add_assoc,mul_add,mul_one,sum_sub_distrib,sum_add_distrib,hp.2,
    (flat_law (E:=A)).2] at h
  rw [relative_sum hp]
  simp only [mul_add,sum_add_distrib]
  linarith only [h]

theorem relative_nonneg (hp : p ∈ laws A) : 0 ≤ relative p := by
  simpa using relative_test hp (fun _ => 0) (by norm_num)

theorem chi_term (hx : 0 ≤ x) (hy : 0 < y) :
    x*(log x - log y) ≤ (x-y)^2/y + x-y := by
  rcases hx.eq_or_lt with hr|hr
  · rw [← hr,zero_mul]
    field_simp
    nlinarith
  have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hr hy)) hx
  rw [log_div hr.ne' hy.ne'] at h
  apply h.trans
  exact le_of_eq (by field_simp; ring)

theorem relative_chi (hp : p ∈ laws A) :
    relative p ≤ ∑ a, (p a-flat A a)^2 / flat A a := by
  have : Nonempty A := laws_nonempty hp
  have h := sum_le_sum (s:=univ) fun a _ => chi_term (hp.1 a) (flat_pos a)
  rw [sum_sub_distrib,sum_add_distrib,hp.2,(flat_law (E:=A)).2,add_sub_cancel_right] at h
  rw [relative_sum hp]
  exact h

end ATG.Graphs
