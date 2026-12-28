module

public import ATG.B.Decay
public import ATG.B.Disjointness
import Mathlib.Tactic.FieldSimp

/-! Explicit gains for the middle two levels. -/
@[expose] public section
noncomputable section
namespace ATG.B.Dense.Central
set_option exponentiation.threshold 1024

open Finset Nat Crown
variable {b t d k s n : ℕ}

theorem paid (hb : 22 ≤ b) (hd' : 198 ≤ t+b) (ht : 2 ≤ t) (hd : t+b ≤ 10*b)
    (hk : k ≤ t) (hl : 4*(t+b) ≤ 9*k) :
    (t.choose k + (b:ℝ)*t.choose (k-1)) ≤
      (charge (t+b)-charge t) * ((t+b).choose k:ℝ) := by
  have e : (t:ℝ)+b ≤ 10*b := by exact_mod_cast hd
  have hp : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hq : (0:ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  have hf : 1/(400*(b:ℝ)) ≤ charge (t+b)-charge t := by
    unfold charge
    push_cast
    rw [sub_sub_sub_cancel_left]
    field_simp
    nlinarith [mul_le_mul (show (t:ℝ) ≤ 10*b by linarith) e
      (show 0 ≤ (t:ℝ)+b by positivity) (by positivity)]
  apply le_trans _ (mul_le_mul_of_nonneg_right hf (by positivity))
  rw [one_div,inv_mul_eq_div,le_div_iff₀ (by positivity),mul_comm]
  exact omitted hb hd' hk hl

theorem recurrence : Recurs 9 reward := by
  intro d k B hb h
  have hd := large h
  obtain ⟨lo,hi⟩ := active h
  refine ⟨by omega,by omega,by omega,?_⟩
  let t := d-#B
  have et : t+#B=d := by unfold t; omega
  have hp : 2 ≤ t := by omega
  have hk : #B < k := by omega
  have h1 := paid (b:=#B) (k:=k) (by omega) (by omega) hp (by omega) (by omega) (by omega)
  have ht : (100:ℝ) < t := by exact_mod_cast (show 100 < t by omega)
  have htax : 0 ≤ charge t := by
    have ht' : (0:ℝ) < t := by linarith
    unfold charge
    field_simp
    linarith
  have h2 := bad_weight B (fun j => value t (k-j))
  have hv : (∑ A ∈ B.powerset, value t (k-#A)) =
      pair (t+#B) k - charge t * (t+#B).choose k := by
    simp only [value,sum_sub_distrib,←mul_sum,sum_pair hp hk,vandermonde t hk.le]
  rw [hv,Nat.sub_zero] at h2
  have hu (r) : value t r ≤ t.choose r := by
    unfold value
    exact (sub_le_self _ (mul_nonneg htax (by positivity))).trans (pair_le _ _)
  have h3 := add_le_add (hu k) (mul_le_mul_of_nonneg_left (hu (k-1))
    (Nat.cast_nonneg (α:=ℝ) #B))
  rw [et] at h1 h2
  simp only [reward,div_eq_mul_inv,←sum_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  change value d k ≤ ∑ A ∈ options B, value t (k-#A)
  rw [value]
  linarith

theorem middle_reward (hs : 127 ≤ s) (hd : d+27 = 2*s) (hk : k+2 = s) :
    (d.choose k:ℝ) / 2^211 ≤ reward d k := by
  have hh : (227:ℝ) ≤ d := by exact_mod_cast (show 227 ≤ d by omega)
  have he : (d:ℝ)+23 = 2*k := by exact_mod_cast (show d+23=2*k by omega)
  have hg : charge d + 1/2^13 ≤ (k:ℝ)*((d:ℝ)-k)/(d*(d-1:ℝ)) := by
    have h0 : (0:ℝ) < d := by linarith
    have h1 : (0:ℝ) < d-1 := by linarith
    unfold charge
    field_simp
    nlinarith [congrArg (fun x : ℝ => x^2) he,
      mul_nonneg (sub_nonneg.mpr hh) (by positivity : (0:ℝ) ≤ d)]
  rw [reward,value,pair_eq (by omega) (by omega),le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hg (Nat.cast_nonneg (α:=ℝ) (d.choose k))]

theorem middle [NeZero n] (hn : 3 ≤ n) {a : ℕ} (ha : n ≤ 2*a+1) (hs : 127 ≤ s) {p : ℝ} (hp : 0 < p)
    (hu : p*(2*s:ℝ) ≤ s-25) (h : (a:ℝ) ≤ (p^27/2^211) * centralBinom s) :
    Design n (2*s) s (2*s-s-1) := by
  let m := 2*s-27
  let j := s-2
  have hm : m+27 = 2*s := by unfold m; omega
  have hj : j+2 = s := by unfold j; omega
  have hm' : (m:ℝ)+27 = 2*s := by exact_mod_cast hm
  have hj' : (j:ℝ)+2 = s := by exact_mod_cast hj
  have hshift := shift (d := m) (k := j) hp (by decide : 2 ≤ 27)
    (by push_cast; rw [hm']; linarith) (by push_cast; rw [hm']; linarith)
  rw [hm,hj] at hshift
  have hn' : (a:ℝ) ≤ reward m j := by
    apply le_trans _ (middle_reward hs hm hj)
    rw [div_mul_eq_mul_div] at h
    exact h.trans (div_le_div_of_nonneg_right hshift (by positivity))
  obtain ⟨B,test,_,hb,hf⟩ := traversal recurrence (range m) true
  rw [card_range] at hb
  have hroom : j+2*#B ≤ #(range m) := by rw [card_range]; omega
  obtain ⟨X,Q,_,_,_,hq,r,hr,f,w,hw⟩ := hf j hroom
  rw [card_range] at hr
  have hnr : a ≤ r := by exact_mod_cast hn'.trans hr
  rw [← hm,← hj]
  exact fold_cycle hn (by omega) hw _ (card_range m)
    (fun i hi => (hq _ _ (hw.atPt i hi).2).1)

end ATG.B.Dense.Central
