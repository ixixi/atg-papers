module

public import ATG.B.Mass
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Nat.Choose.Bounds

/-! Near the middle, omitted prefixes are exponentially rare. -/
@[expose] public section
noncomputable section
namespace ATG.B.Dense.Central
set_option exponentiation.threshold 1024

open Finset
variable {b d t k : ℕ}

theorem avoid (h : 3*(t+b) ≤ 8*k) (hk : k ≤ t) :
    (t.choose k:ℝ) ≤ (5/8)^b * (t+b).choose k := by
  induction b with
  | zero => simp
  | succ b ih =>
    apply le_trans (ih (by omega))
    rw [pow_succ,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hn : 8*(t+b).choose k ≤ 5*(t+b+1).choose k := by
      apply Nat.le_of_mul_le_mul_right _ (show 0 < t+b+1 by omega)
      rw [Nat.mul_assoc,Nat.choose_mul_succ_eq]
      nlinarith [Nat.mul_le_mul_left ((t+b+1).choose k) (show 8*(t+b+1-k) ≤ 5*(t+b+1) by omega)]
    rw [div_mul_eq_mul_div,le_div_iff₀ (by norm_num),mul_comm]
    exact_mod_cast hn

theorem exponential (ha : 29 ≤ b) : 242*((b:ℝ)+1)^2*(5/8)^b ≤ 1 := by
  induction b, ha using Nat.le_induction with
  | base => norm_num
  | succ b hb ih =>
    have hb' : (29:ℝ) ≤ b := by exact_mod_cast hb
    rw [pow_succ _ b,Nat.cast_succ]
    apply le_trans _ ih
    have he : 242*((b:ℝ)+1+1)^2*(5/8) ≤ 242*((b:ℝ)+1)^2 := by nlinarith
    rw [← mul_assoc,mul_right_comm]
    exact mul_le_mul_of_nonneg_right he (by positivity)

theorem omitted (hb : 30 ≤ b) (hk : k ≤ t) (hl : 2*(t+b) ≤ 5*k) :
    121*(b:ℝ) * (t.choose k + (b:ℝ)*t.choose (k-1)) ≤ (t+b).choose k := by
  let q : ℝ := (5/8)^(b-1)
  have he : 242*(b:ℝ)^2*q ≤ 1 := by
    have h := exponential (b:=b-1) (by omega)
    rw [← Nat.cast_one (R:=ℝ),← Nat.cast_add,Nat.sub_add_cancel (by omega),Nat.cast_one] at h
    exact h
  have hh : (t+(b-1)).choose (k-1)+(t+(b-1)).choose k = (t+b).choose k := by
    have := Nat.choose_succ_succ' (t+(b-1)) (k-1)
    rw [show t+(b-1)+1=t+b by omega,show k-1+1=k by omega] at this
    exact this.symm
  have h1 : (t.choose k:ℝ) ≤ q * (t+b).choose k := by
    apply le_trans (avoid (b:=b-1) (by omega) hk)
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by omega)) (by positivity)
  have h2 : (t.choose (k-1):ℝ) ≤ q * (t+b).choose k := by
    apply le_trans (avoid (b:=b-1) (by omega) (by omega))
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by omega)) (by positivity)
  have h3 : 1 ≤ (b:ℝ) := by exact_mod_cast (show 1 ≤ b by omega)
  have h4 := h1.trans (le_mul_of_one_le_left (by unfold q; positivity) h3)
  apply le_trans (mul_le_mul_of_nonneg_left (add_le_add h4
    (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))) (by positivity))
  linarith only [mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α:=ℝ) ((t+b).choose k))]

def charge (d : ℕ) : ℝ := 249/1000 - 1/(d:ℝ)
def value (d k : ℕ) := pair d k - charge d * d.choose k
def reward (d k : ℕ) := value d k / 2^301

theorem large (h : 1 < reward d k) : 300 < d := by
  by_contra! hd
  have h1 : -1 ≤ charge d := by
    have h : (1:ℝ)/d ≤ 1 := by
      by_cases hz : d=0
      · simp [hz]
      exact div_le_self (by positivity) (by exact_mod_cast (show 1 ≤ d by omega))
    unfold charge
    linarith
  have h2 : (d.choose k:ℝ) ≤ (2:ℝ)^300 := by
    exact_mod_cast (Nat.choose_le_two_pow d k).trans
      (Nat.pow_le_pow_right (by decide : 0 < 2) hd)
  rw [reward,value,lt_div_iff₀ (by positivity),pow_succ (2:ℝ) 300] at h
  linarith only [h,h2,pair_le d k,mul_le_mul_of_nonneg_right h1
    (Nat.cast_nonneg (α:=ℝ) (d.choose k))]

theorem active (h : 1 < reward d k) : 2*d ≤ 5*k ∧ 5*k ≤ 3*d := by
  have hd := large h
  have hd' : (300:ℝ) < d := by exact_mod_cast hd
  have hk : k ≤ d := by
    by_contra! he'
    rw [reward,value,Nat.choose_eq_zero_of_lt he',Nat.cast_zero,mul_zero,sub_zero,
      lt_div_iff₀ (by positivity)] at h
    have hh := pair_le d k
    rw [Nat.choose_eq_zero_of_lt he',Nat.cast_zero] at hh
    exact not_lt_of_ge (by positivity : (0:ℝ) ≤ 1*2^301) (h.trans_le hh)
  have ht : 49/200 ≤ charge d := by
    unfold charge
    have hd0 : (0:ℝ) < d := by linarith
    field_simp
    linarith
  have hi : 49/200 < (k:ℝ)*((d:ℝ)-k)/(d*(d-1:ℝ)) := by
    rw [reward,value,pair_eq (by omega) hk,lt_div_iff₀ (by positivity)] at h
    by_contra! he
    exact not_lt_of_ge (by positivity : (0:ℝ) ≤ 1*2^301) (h.trans_le (sub_nonpos.mpr
      (mul_le_mul_of_nonneg_right (he.trans ht) (Nat.cast_nonneg (α:=ℝ) (d.choose k)))))
  rw [lt_div_iff₀ (by have h0 : (0:ℝ)<d := by linarith
                      have h1 : (0:ℝ)<d-1 := by linarith
                      positivity)] at hi
  have he : (0:ℝ) < (5*(k:ℝ)-2*d)*(3*d-5*(k:ℝ)) := by nlinarith
  have hl : 2*(d:ℝ) ≤ 5*k := by
    by_contra! hh
    exact he.not_ge (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  have hu : 5*(k:ℝ) ≤ 3*d := by
    by_contra! hh
    exact he.not_ge (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))
  exact ⟨by exact_mod_cast hl,by exact_mod_cast hu⟩

end ATG.B.Dense.Central
