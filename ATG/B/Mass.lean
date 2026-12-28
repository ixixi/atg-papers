module

public import ATG.B.Potential
import Mathlib.Tactic.FieldSimp

/-! Recovering the cost of dropping prefixes of sizes zero and one. -/
@[expose] public section
noncomputable section
namespace ATG.B.Dense

open Finset
open scoped Classical
variable {B : F} {d k t b L : ℕ}

theorem sum_pair (ht : 2 ≤ t) (hk : #B < k) :
    (∑ A ∈ B.powerset, pair t (k-#A)) = pair (t+#B) k := by
  have hv := vandermonde (B:=B) (t-2) (k:=k-1) (by omega)
  rw [show t-2+#B=t+#B-2 by omega] at hv
  have e : pair (t+#B) k = ((t+#B-2).choose (k-1):ℝ) := by rw [pair,ite_eq_right (by omega)]
  rw [e,← hv]
  apply sum_congr rfl
  intro A hA
  have := card_le_card (mem_powerset.mp hA)
  rw [pair,ite_eq_right (by omega),show k-#A-1=k-1-#A by omega]

theorem sum_amount (ht : 2 ≤ t) (hk : #B < k) (L : ℕ) :
    (∑ A ∈ B.powerset, amount L t (k-#A)) =
      pair (t+#B) k - tax L t * (t+#B).choose k := by
  simp only [amount,sum_sub_distrib,←mul_sum,sum_pair ht hk,vandermonde t hk.le]

theorem rebate (hl : 1 ≤ L) (hb : 2 ≤ b) (ht : 2 ≤ t) (hd : t+b ≤ 2*L*b) :
    24*(L:ℝ)^2/b ≤ tax L (t+b) - tax L t := by
  have e : (t:ℝ)+b ≤ 2*L*(b:ℝ) := by exact_mod_cast hd
  have hp : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hq : (0:ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  have hr : (0:ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have f := mul_le_mul (show (t:ℝ) ≤ 2*L*(b:ℝ) by linarith) e
    (show 0 ≤ (t:ℝ)+b by positivity) (by positivity)
  unfold tax reserve
  push_cast
  rw [sub_sub_sub_cancel_left]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left f (show 0 ≤ (L:ℝ)^2 by positivity)]

theorem recurrence (hl : 1 ≤ L) : Recurs L (gain L) := by
  intro d k B hb h
  obtain ⟨hb',hd,lo,hi,htax⟩ := active hl hb h
  refine ⟨by omega,lo,hi,?_⟩
  let t := d-#B
  have et : t+#B=d := by unfold t; omega
  have hp : 2 ≤ t := by omega
  have hk : #B < k := by omega
  have h1 := low_mass hl hb' (show t ≤ 2*L*#B by omega) lo
  have h2 := rebate hl hb' hp (show t+#B ≤ 2*L*#B by omega)
  have h3 : (t.choose k + (#B:ℝ)*t.choose (k-1)) ≤
      (tax L (t+#B)-tax L t) * ((t+#B).choose k:ℝ) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right h2 (by positivity))
    rw [div_mul_eq_mul_div,le_div_iff₀ (by exact_mod_cast (show 0 < #B by omega)),mul_comm]
    exact h1
  have h4 := bad_weight B (fun j => amount L t (k-j))
  rw [sum_amount hp hk L,Nat.sub_zero] at h4
  have hu (r) : amount L t r ≤ t.choose r := by
    unfold amount
    exact (sub_le_self _ (mul_nonneg htax (by positivity))).trans (pair_le _ _)
  have h5 := add_le_add (hu k) (mul_le_mul_of_nonneg_left (hu (k-1))
    (Nat.cast_nonneg (α:=ℝ) #B))
  rw [et] at h3 h4
  simp only [gain,div_eq_mul_inv,←sum_mul]
  apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr (base_pos L).le)
  change amount L d k ≤ ∑ A ∈ options B, amount L t (k-#A)
  rw [amount]
  linarith

end ATG.B.Dense
