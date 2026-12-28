module

public import ATG.B.Weights
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Nat.Choose.Bounds

/-! Proving the scalar recurrence by summing a potential exactly over every prefix. -/
@[expose] public section
noncomputable section
namespace ATG.B.Dense

open Finset
open scoped Classical
variable {B : F} {d k t b L : ℕ}

def pair (d k : ℕ) : ℝ := if k=0 ∨ d=0 then 0 else (d-2).choose (k-1)
def reserve (L : ℕ) := 96*L^4
def tax (L d : ℕ) : ℝ := 16/(L:ℝ) - reserve L/(d:ℝ)
def cut (L : ℕ) := (1+reserve L)*L
def base (L : ℕ) : ℝ := (1+(reserve L:ℝ))*2^cut L
def amount (L d k : ℕ) : ℝ := pair d k - tax L d * d.choose k
def gain (L d k : ℕ) : ℝ := amount L d k / base L

theorem base_pos (L : ℕ) : 0 < base L := by unfold base; positivity

/-- The binomial formula for the interior levels and all boundary values. -/
theorem pair_cases (d k : ℕ) :
    pair d k = if 0 < k ∧ k < d then ((d-2).choose (k-1) : ℝ)
      else if d = 1 ∧ k = 1 then 1 else 0 := by
  by_cases h : 0 < k ∧ k < d
  · rw [ite_eq_left h, pair, ite_eq_right (by omega)]
  rw [ite_eq_right h]
  by_cases e : d = 1 ∧ k = 1
  · simp [e.1, e.2, pair]
  rw [ite_eq_right e, pair]
  split
  · rfl
  rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]

theorem pair_le (d k : ℕ) : pair d k ≤ d.choose k := by
  by_cases h : k = 0
  · simp [pair,h]
  by_cases hd : d = 0
  · simp [pair,hd]
  rw [pair,ite_eq_right (by omega)]
  exact_mod_cast (Nat.choose_le_choose _ (show d-2 ≤ d-1 by omega)).trans
    (show (d-1).choose (k-1) ≤ d.choose k by
      have := Nat.choose_succ_succ' (d-1) (k-1)
      rw [show d-1+1=d by omega,show k-1+1=k by omega] at this
      omega)

theorem pair_eq (hd : 2 ≤ d) (hk : k ≤ d) :
    pair d k = (k:ℝ) * ((d:ℝ)-k) / ((d:ℝ)*(d-1:ℝ)) * d.choose k := by
  by_cases h : k = 0
  · simp [pair,h]
  have he := Nat.choose_mul_succ_eq (d-2) (k-1)
  have he' := Nat.add_one_mul_choose_eq (d-1) (k-1)
  rw [show d-2+1=d-1 by omega,show d-1-(k-1)=d-k by omega] at he
  rw [show d-1+1=d by omega,show k-1+1=k by omega] at he'
  have h1 : (pair d k) * ((d:ℝ)-1) = ((d-1).choose (k-1):ℝ) * (d-k:ℝ) := by
    rw [pair,ite_eq_right (by omega),←Nat.cast_sub hk,←Nat.cast_one (R:=ℝ),←Nat.cast_sub (show 1 ≤ d by omega)]
    exact_mod_cast he
  have h2 : (d:ℝ) * ((d-1).choose (k-1):ℝ) = (d.choose k:ℝ)*k := by exact_mod_cast he'
  have hh : 1 < (d:ℝ) := by exact_mod_cast (show 1 < d by omega)
  field_simp
  linear_combination (d:ℝ)*h1 + (d-k:ℝ)*h2

theorem small (hd : d ≤ cut L) : gain L d k ≤ 1 := by
  have h1 : -(reserve L:ℝ) ≤ tax L d := by
    have h : (reserve L:ℝ)/(d:ℝ) ≤ reserve L := by
      by_cases hz : d=0
      · simp [hz]
      exact div_le_self (by positivity) (by exact_mod_cast (show 1 ≤ d by omega))
    unfold tax
    linarith [show (0:ℝ) ≤ 16/(L:ℝ) by positivity]
  have h2 : (d.choose k:ℝ) ≤ (2:ℝ)^cut L := by
    exact_mod_cast (Nat.choose_le_two_pow d k).trans
      (Nat.pow_le_pow_right (by decide : 0 < 2) hd)
  rw [gain,div_le_iff₀ (base_pos L),one_mul,amount,base]
  have hh : pair d k ≤ d.choose k := pair_le _ _
  nlinarith [mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α:=ℝ) (d.choose k)),
    mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α:=ℝ) (reserve L))]

theorem active (hl : 1 ≤ L) (hb : b = d/L) (h : 1 < gain L d k) :
    2 ≤ b ∧ d ≤ 2*L*b ∧ 2*b ≤ k ∧ k+4*b ≤ d ∧ 0 ≤ tax L (d-b) := by
  have hd : cut L < d := by
    by_contra! hd
    exact h.not_ge (small hd)
  have hg : 1+reserve L ≤ b := by
    rw [hb,Nat.le_div_iff_mul_le hl]
    exact hd.le
  have ha : 1 ≤ reserve L :=
    Nat.mul_pos (by decide) (pow_pos hl _)
  have hp : 2 ≤ b := by omega
  have he : b*L ≤ d := hb.symm ▸ Nat.div_mul_le_self d L
  have ht : d ≤ 2*L*b := by
    have hlt := (Nat.div_lt_iff_lt_mul hl).mp (show d/L < b+1 by omega)
    nlinarith
  have hdb : b ≤ d := by nlinarith
  have hp' : (b:ℝ)*(L:ℝ) ≤ d := by exact_mod_cast he
  have h1 : (1:ℝ) ≤ L := by exact_mod_cast hl
  have h2 : (2:ℝ) ≤ b := by exact_mod_cast hp
  have h3 : (1:ℝ)+(reserve L:ℝ) ≤ b := by exact_mod_cast hg
  have h4 : (b:ℝ) ≤ d := by exact_mod_cast hdb
  have hd' : 0 < (d:ℝ) := by linarith
  have hl' : 0 < (L:ℝ) := by linarith
  have ht' : 15/(L:ℝ) ≤ tax L d := by
    unfold tax
    field_simp
    nlinarith
  have hk' : k ≤ d := by
    by_contra! he'
    rw [gain,amount,Nat.choose_eq_zero_of_lt he',Nat.cast_zero,mul_zero,sub_zero,
      lt_div_iff₀ (base_pos _)] at h
    have hh := pair_le d k
    rw [Nat.choose_eq_zero_of_lt he',Nat.cast_zero] at hh
    linarith [base_pos L]
  have hineq : 15/(L:ℝ) < (k:ℝ) * ((d:ℝ)-k) / ((d:ℝ)*(d-1:ℝ)) := by
    rw [gain,amount,pair_eq (by omega) hk',lt_div_iff₀ (base_pos L)] at h
    by_contra! h'
    have := mul_le_mul_of_nonneg_right (h'.trans ht') (Nat.cast_nonneg (α:=ℝ) (d.choose k))
    linarith [base_pos L]
  have hd1 : 0 < (d:ℝ) - 1 := by linarith
  field_simp at hineq
  have hk : (k:ℝ) ≤ d := by exact_mod_cast hk'
  have h5 : (k:ℝ)*(L:ℝ) * ((d:ℝ)-k) ≤ (k:ℝ)*(L:ℝ)*d := by gcongr; linarith
  have h6 : (k:ℝ)*(((d:ℝ)-k)*L) ≤ (d:ℝ)*(((d:ℝ)-k)*L) := by gcongr
  have h7 : (2:ℝ)*b ≤ k := by
    by_contra! he'
    nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he'.le hl'.le) hd'.le,
      mul_le_mul_of_nonneg_right hp' hd'.le]
  have h8 : (k:ℝ)+4*b ≤ d := by
    by_contra! he'
    have hh : (d:ℝ)-k ≤ 4*b := by linarith
    nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh hl'.le) hd'.le,
      mul_le_mul_of_nonneg_right hp' hd'.le]
  refine ⟨hp,ht,by exact_mod_cast h7,by exact_mod_cast h8,?_⟩
  unfold tax
  rw [Nat.cast_sub hdb]
  have hd2 : 0 < (d:ℝ)-b := by linarith
  field_simp
  nlinarith

end ATG.B.Dense
