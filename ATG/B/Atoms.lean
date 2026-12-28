module

public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import all Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-! Binomial bounds, including the square-root correction, in natural logs. -/
@[expose] public section
noncomputable section
namespace ATG.B.Atoms
open Real Stirling

def low := log (2 * π) / 2

def high := log (stirlingSeq 1) + log 2 / 2

theorem fact_le {m : ℕ} (hm : 0 < m) :
    log m.factorial ≤ m * log m - m + log m / 2 + high := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have h : log (stirlingSeq (k+1)) ≤ log (stirlingSeq 1) :=
    log_stirlingSeq'_antitone (Nat.zero_le k)
  rw [log_stirlingSeq_formula,log_div (by positivity) (by positivity),log_exp,
    log_mul (by norm_num) (by positivity)] at h
  unfold high
  change log (Nat.factorial (k+1)) ≤ (↑(k+1 : ℕ) : ℝ) * log ↑(k+1 : ℕ) -
    ↑(k+1 : ℕ) + log ↑(k+1 : ℕ)/2 + _
  linarith

theorem log_choose (a b : ℕ) :
    log ((a+b).choose a) = log (a+b).factorial - log a.factorial - log b.factorial := by
  have he := Nat.add_choose_mul_factorial_mul_factorial b a
  rw [Nat.add_comm b a] at he
  have hp : 0 < (a+b).choose a := Nat.choose_pos (by omega)
  have ha := Nat.factorial_pos a
  have hb := Nat.factorial_pos b
  have he' := congrArg (fun n : ℕ => log n) he
  rw [Nat.cast_mul,Nat.cast_mul,log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity)] at he'
  linarith

theorem tangent {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    x * (log y - log x) ≤ y - x := by
  have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hy hx)) hx.le
  rwa [log_div hy.ne' hx.ne',mul_sub x (y/x),mul_div_cancel₀ _ hx.ne',mul_one] at h

theorem shifted (a : ℕ) :
    (a + 1/2:ℝ) * log (a + 1/2) - a - 1 + low ≤ log a.factorial := by
  have h := le_log_factorial_stirling (Nat.succ_ne_zero a)
  have := Nat.factorial_pos a
  rw [Nat.factorial_succ,Nat.cast_mul,log_mul (y := (a.factorial:ℝ)) (by positivity) (by positivity)] at h
  push_cast at h
  unfold low
  have he := log_le_log (by positivity : (0:ℝ) < a+1/2) (by linarith : (a:ℝ)+1/2 ≤ a+1)
  nlinarith [mul_le_mul_of_nonneg_left he (show (0:ℝ) ≤ a+1/2 by positivity)]

def atomConst (p : ℝ) := high - 2*low + 2 - (log p + log (1-p))/2

theorem atom_le {a b : ℕ} {p : ℝ} (hp : 0 < p) (hq : p < 1) (hd : 0 < a+b) :
    log ((a+b).choose a) + a*log p + b*log (1-p) ≤
      atomConst p - log (a+b:ℝ)/2 := by
  have h := fact_le hd
  have h1 : 0 < (a+b:ℝ) := by exact_mod_cast hd
  have h2 := sub_pos.mpr hq
  have u := tangent (by positivity : (0:ℝ) < a+1/2) (mul_pos hp h1)
  have v := tangent (by positivity : (0:ℝ) < b+1/2) (mul_pos h2 h1)
  rw [log_mul hp.ne' h1.ne'] at u
  rw [log_mul h2.ne' h1.ne'] at v
  rw [log_choose]
  unfold atomConst
  push_cast at h
  linarith only [u,v,shifted a,shifted b,h]

theorem close_le {a : ℕ} {x : ℝ} (hx : 1 ≤ x) (ha : 0 < a) (hd : (a:ℝ) ≤ x+1) :
    (a:ℝ) * log a ≤ a * log x + 2 := by
  have ht := tangent (by linarith : 0 < x) (by positivity : (0:ℝ) < a)
  by_cases he : log (a:ℝ) ≤ log x
  · linarith [mul_le_mul_of_nonneg_left he (show (0:ℝ) ≤ a by positivity)]
  have h : (a:ℝ) ≤ 2*x := by linarith
  nlinarith [mul_le_mul_of_nonneg_right h (sub_nonneg.mpr (le_of_not_ge he))]

def loss (p : ℝ) := 2*high - low + 4 - log p - log (1-p)

theorem entropy (p : ℝ) : binEntropy p = -p*log p - (1-p)*log (1-p) := by
  rw [binEntropy,log_inv,log_inv]; ring

theorem binom_ge {a b : ℕ} {p : ℝ} (hp : 0 < p) (hq : p < 1)
    (ha : 0 < a) (hb : 0 < b) (h₁ : 1 ≤ (a+b:ℝ)*p) (h₂ : 1 ≤ (a+b:ℝ)*(1-p))
    (h₃ : (a:ℝ) ≤ (a+b:ℝ)*p+1) (h₄ : (b:ℝ) ≤ (a+b:ℝ)*(1-p)+1) :
    (a+b:ℝ)*binEntropy p - log (a+b:ℝ)/2 - loss p ≤ log ((a+b).choose a) := by
  have ha' : (0:ℝ) < a := by positivity
  have hb' : (0:ℝ) < b := by positivity
  have h := le_log_factorial_stirling (show a+b ≠ 0 by omega)
  push_cast at h
  have f := close_le h₁ ha h₃
  have g := close_le h₂ hb h₄
  rw [log_mul (by positivity) hp.ne'] at f
  rw [log_mul (by positivity) (sub_pos.mpr hq).ne'] at g
  have hp' := log_neg hp hq
  have hq' := log_neg (sub_pos.mpr hq) (show 1-p < 1 by linarith)
  have h₅ : (a+b:ℝ)*p-1 ≤ a := by linarith
  have h₆ : (a+b:ℝ)*(1-p)-1 ≤ b := by linarith

  rw [log_choose,entropy]
  unfold loss low
  linarith only [h,f,g,fact_le ha,fact_le hb,
    log_le_log ha' (show (a:ℝ) ≤ a+b by linarith),log_le_log hb' (show (b:ℝ) ≤ a+b by linarith),
    mul_le_mul_of_nonpos_right h₅ hp'.le,mul_le_mul_of_nonpos_right h₆ hq'.le]

end ATG.B.Atoms
