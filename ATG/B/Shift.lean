module

public import ATG.B.Central
import Mathlib.Tactic.FieldSimp

/-! Explicit shifts for the bipartite disjointness problem. -/
@[expose] public section
noncomputable section
namespace ATG.B.Dense.Central
set_option exponentiation.threshold 1024

open Finset Nat Crown
variable {k s : ℕ}

theorem combine_le (k c : ℕ) (hk : k ≤ c) : centralBinom c * centralBinom k ≤ centralBinom (k+c) := by
  have h := vandermonde (B:=range (2*k)) (2*c) (k:=k+c) (by rw [card_range]; omega :
    #(range (2*k)) ≤ k+c)
  rw [card_range,show 2*c+2*k=2*(k+c) by omega] at h
  have hu := layer (range (2*k)) k (fun j => ((2*c).choose (k+c-j):ℝ))
  rw [card_range,show k+c-k=c by omega] at hu
  suffices (↑((2*k).choose k):ℝ)*((2*c).choose c:ℝ) ≤ (2*(k+c)).choose (k+c) by
    rw [mul_comm]
    exact_mod_cast this
  rw [← h,← hu]
  exact sum_le_sum_of_subset_of_nonneg
    (fun A hA => mem_powerset.mpr (mem_powersetCard.mp hA).1) (by intros; positivity)

theorem combine (k c : ℕ) : centralBinom c * centralBinom k ≤ centralBinom (k+c) := by
  rcases le_total k c with h|h
  · exact combine_le k c h
  rw [mul_comm,Nat.add_comm]
  exact combine_le c k h

theorem big_ratio (hk : 500 ≤ k) (c : ℕ) :
    (999/250:ℝ)^c * centralBinom k ≤ centralBinom (k+c) := by
  induction c with
  | zero => simp
  | succ c ih =>
    have hh : (k+c+1:ℝ)*centralBinom (k+c+1) = 2*(2*((k:ℝ)+c)+1)*centralBinom (k+c) := by
      exact_mod_cast succ_mul_centralBinom_succ (k+c)
    have hk' : (500:ℝ) ≤ k := by exact_mod_cast hk
    rw [pow_succ,mul_comm ((999/250:ℝ)^c),mul_assoc,← Nat.add_assoc]
    apply le_trans (mul_le_mul_of_nonneg_left ih (by positivity))
    apply le_of_mul_le_mul_left _ (show (0:ℝ)<k+c+1 by positivity)
    rw [hh,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α:=ℝ) c]) (by positivity)

theorem numeric_cycles {c : ℕ} (k : ℕ) (hc : 127 ≤ c) {n : ℕ} [NeZero n]
    (hn : 3 ≤ n) (hu : n ≤ 2*centralBinom k + 1) :
    Design n (2*(k+c)) (k+c) (2*(k+c)-(k+c)-1) := by
  have hs : 127 ≤ k+c := by omega
  have hs' : (127:ℝ) ≤ (k:ℝ)+c := by exact_mod_cast hs
  have hb : (2:ℝ)^247*centralBinom k ≤ centralBinom (k+c) := by
    have he : 2^247 ≤ centralBinom 127 := by
      have := Nat.four_pow_lt_mul_centralBinom 127 (by decide)
      omega
    have he' := he.trans (centralBinom_strictMono.monotone hc)
    exact_mod_cast (Nat.mul_le_mul_right (centralBinom k) he').trans (combine k c)
  exact middle hn hu hs (show (0:ℝ)<2/5 by norm_num) (by push_cast; linarith) (by
    apply le_trans _ (mul_le_mul_of_nonneg_left hb (by positivity))
    rw [← mul_assoc]
    exact le_mul_of_one_le_left (by positivity) (by norm_num))

theorem numeric_shift {c : ℕ} (k : ℕ) (hc : 127 ≤ c) :
    2*centralBinom k + 1 ≤ w (k+c) := by
  let n := 2*centralBinom k + 1
  have hn : 3 ≤ n := by unfold n; have := Nat.centralBinom_pos k; omega
  have : NeZero n := ⟨by omega⟩
  have hh := numeric_cycles k hc hn (le_refl n)
  exact (max_length (long_path (cut_cycle hn hh))).1

theorem eventual_cycles {c : ℕ} (hk : 500 ≤ k) (hc : 120 ≤ c) {n : ℕ} [NeZero n]
    (hn : 3 ≤ n) (hu : n ≤ 2*centralBinom k + 1) :
    Design n (2*(k+c)) (k+c) (2*(k+c)-(k+c)-1) := by
  have hs : (620:ℝ) ≤ (k:ℝ)+c := by exact_mod_cast (show 620 ≤ k+c by omega)
  have hb := (big_ratio hk 120).trans (Nat.cast_le.mpr
    (centralBinom_strictMono.monotone (show k+120 ≤ k+c by omega)))
  exact middle hn hu (show 127 ≤ k+c by omega)
    (show (0:ℝ)<479/1000 by norm_num) (by push_cast; linarith) (by
      apply le_trans _ (mul_le_mul_of_nonneg_left hb (by positivity))
      rw [← mul_assoc]
      exact le_mul_of_one_le_left (by positivity) (by norm_num))

theorem eventual_shift {c : ℕ} (hk : 500 ≤ k) (hc : 120 ≤ c) :
    2*centralBinom k + 1 ≤ w (k+c) := by
  let n := 2*centralBinom k + 1
  have hn : 3 ≤ n := by unfold n; have := Nat.centralBinom_pos k; omega
  have : NeZero n := ⟨by omega⟩
  have hh := eventual_cycles hk hc hn (le_refl n)
  exact (max_length (long_path (cut_cycle hn hh))).1

end ATG.B.Dense.Central
