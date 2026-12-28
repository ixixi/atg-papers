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

theorem big_ratio (hk : 1250 ≤ k) (c : ℕ) :
    (399/100:ℝ)^c * centralBinom k ≤ centralBinom (k+c) := by
  induction c with
  | zero => simp
  | succ c ih =>
    have hh : (k+c+1:ℝ)*centralBinom (k+c+1) = 2*(2*((k:ℝ)+c)+1)*centralBinom (k+c) := by
      exact_mod_cast succ_mul_centralBinom_succ (k+c)
    have hk' : (1250:ℝ) ≤ k := by exact_mod_cast hk
    rw [pow_succ,mul_comm ((399/100:ℝ)^c),mul_assoc,← Nat.add_assoc]
    apply le_trans (mul_le_mul_of_nonneg_left ih (by positivity))
    apply le_of_mul_le_mul_left _ (show (0:ℝ)<k+c+1 by positivity)
    rw [hh,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α:=ℝ) c]) (by positivity)

theorem numeric_shift (k : ℕ) : centralBinom k ≤ w (k+180) := by
  let s := k+180
  have hs : 180 ≤ s := by unfold s; omega
  have hs' : (180:ℝ) ≤ s := by exact_mod_cast hs
  let n := 4*centralBinom k
  have hn : 3 ≤ n := by unfold n; have := Nat.centralBinom_pos k; omega
  have : NeZero n := ⟨by omega⟩
  have hb : (2:ℝ)^352*centralBinom k ≤ centralBinom s := by
    have he : 2^352 ≤ centralBinom 180 := by
      have := Nat.four_pow_lt_mul_centralBinom 180 (by decide)
      omega
    exact_mod_cast (Nat.mul_le_mul_right (centralBinom k) he).trans (combine k 180)
  have hh := middle hn hs (show (0:ℝ)<2/5 by norm_num) (by linarith) (by
    apply le_trans _ (mul_le_mul_of_nonneg_left hb (by positivity))
    unfold n
    push_cast
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
  exact le_trans (show centralBinom k ≤ n by unfold n; omega)
    (max_length (long_path (cut_cycle hn hh))).1

theorem eventual_shift (hk : 1250 ≤ k) : centralBinom k ≤ w (k+171) := by
  have hn : 3 ≤ centralBinom k :=
    (show 3 ≤ centralBinom 2 by decide).trans (centralBinom_strictMono.monotone (by omega))
  have : NeZero (centralBinom k) := ⟨by omega⟩
  have hk' : (1250:ℝ) ≤ k := by exact_mod_cast hk
  have hh := middle hn (show 180 ≤ k+171 by omega)
    (show (0:ℝ)<49/100 by norm_num) (by push_cast; linarith) (by
      apply le_trans _ (mul_le_mul_of_nonneg_left (big_ratio hk 171) (by positivity))
      rw [← mul_assoc]
      exact le_mul_of_one_le_left (by positivity) (by norm_num))
  exact (max_length (long_path (cut_cycle hn hh))).1

end ATG.B.Dense.Central
