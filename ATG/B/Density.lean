module

public import ATG.B.Fold
import Mathlib.Tactic.FieldSimp

/-! Uniform positive density, with 24 run markers and three closing markers. -/
@[expose] public section
noncomputable section
namespace ATG.B.Dense

open Finset
open scoped Classical

variable {k d L r a : ℕ} {p : ℝ}

theorem shift (hp : 0 < p) (ha : a ≤ r) (u : p*(d+r:ℝ) ≤ k)
    (v : p*(d+r:ℝ) ≤ (d:ℝ)-k) :
    p^r * (d+r).choose (k+a) ≤ (d.choose k:ℝ) := by
  induction r generalizing a with
  | zero => simp [show a=0 by omega]
  | succ r ih =>
    push_cast at u v
    have h := show p*(d+r:ℝ) ≤ k by linarith
    have h' := show p*(d+r:ℝ) ≤ (d:ℝ)-k by linarith
    have hd : 0 < (d:ℝ)+r+1 := by positivity
    have step (j) (hj : j ≤ r) (f : ℝ)
        (hf : p*((d:ℝ)+r+1) ≤ f)
        (he : (d+r.succ).choose (k+a) * f = ((d+r:ℝ)+1) * (d+r).choose (k+j)) :
        p^r.succ * (d+r.succ).choose (k+a) ≤ (d.choose k:ℝ) := by
      apply le_trans _ (ih hj h h')
      rw [pow_succ,mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply le_of_mul_le_mul_left _ hd
      rw [← he]
      convert mul_le_mul_of_nonneg_left hf
        (Nat.cast_nonneg (α:=ℝ) ((d+r.succ).choose (k+a))) using 1
      ring
    cases a with
    | succ a =>
      apply step a (by omega) ((k+a:ℝ)+1) (by linarith)
      exact_mod_cast (Nat.add_one_mul_choose_eq (d+r) (k+a)).symm
    | zero =>
      have hkd : k ≤ d := by
        exact_mod_cast (show (k:ℝ) ≤ d by linarith [show 0 ≤ p*(d+r:ℝ) by positivity])
      apply step 0 (by omega) ((d+r:ℝ)+1-k) (by linarith)
      rw [←Nat.cast_add,←Nat.cast_one (R:=ℝ),←Nat.cast_add,
        ←Nat.cast_sub (show k ≤ d+r+1 by omega)]
      exact_mod_cast (show (d+r+1).choose k * (d+r+1-k) = (d+r+1)*(d+r).choose k by
        rw [←Nat.choose_mul_succ_eq,mul_comm])

theorem abundant (hp : 0 < p) (hd : 2 ≤ d) (u : p*d ≤ k)
    (v : p*d ≤ (d:ℝ)-k) (h : 16/(L:ℝ) ≤ p^2/2) :
    (p^2/2 / base L) * d.choose k ≤ gain L d k := by
  have hh : (1:ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have hk : k ≤ d := by
    exact_mod_cast (show (k:ℝ) ≤ d by linarith [show 0 ≤ p*d by positivity])
  have hw : p^2 ≤ (k:ℝ) * ((d:ℝ)-k) / ((d:ℝ)*(d-1:ℝ)) := by
    rw [le_div_iff₀ (by have : 0 < (d:ℝ)-1 := by linarith
                        positivity)]
    nlinarith [mul_le_mul u v (show 0 ≤ p*d by positivity) (by positivity),
      show 0 ≤ p^2*d by positivity]
  have hx : p^2/2 ≤ (k:ℝ) * ((d:ℝ)-k) / ((d:ℝ)*(d-1:ℝ)) - tax L d := by
    unfold tax
    linarith [show 0 ≤ (reserve L:ℝ)/d by positivity]
  rw [gain,amount,pair_eq hd hk,div_mul_eq_mul_div,←sub_mul]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hx (by positivity)) (base_pos L).le

theorem layers : Layers := by
  intro δ hδ hδ'
  let p := δ/2
  have hp : 0 < p := by unfold p; positivity
  have hp' : p ≤ 1 := by unfold p; linarith
  obtain ⟨L,hL⟩ := exists_nat_gt (32/p^2)
  have hl : 0 < (L:ℝ) := lt_trans (by positivity) hL
  have hl' : 1 ≤ L := by exact_mod_cast hl
  have htax : 16/(L:ℝ) ≤ p^2/2 := by
    rw [div_le_iff₀ hl]
    rw [div_lt_iff₀ (by positivity)] at hL
    linarith
  have hlp : 2 ≤ p*(L:ℝ) := by
    rw [div_lt_iff₀ (by positivity)] at hL
    nlinarith [mul_nonneg (show 0 ≤ p-p^2 by nlinarith) hl.le]
  obtain ⟨D,hD⟩ := exists_nat_gt (30/p)
  refine ⟨p^2/2 / base L * p^27,by have := base_pos L; positivity,D+30,?_⟩
  intro d k hd u v n _ hn h
  have hD' : (D:ℝ) ≤ d := by exact_mod_cast (show D ≤ d by omega)
  rw [div_lt_iff₀ hp] at hD
  have h30 : 30 < p*d := by nlinarith
  have u' : (30:ℝ) < k := by unfold p at h30; linarith
  have hk : 2 ≤ k := by
    have : (30:ℕ) < k := by exact_mod_cast u'
    omega
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le (show 27 ≤ d by omega)
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_comm] at hm hj
  subst d k
  push_cast at u v h30
  have hδp : δ = 2*p := by unfold p; ring
  rw [hδp] at u v
  have hu : p*(m+27:ℝ) ≤ j := by linarith
  have hv : p*(m+27:ℝ) ≤ (m:ℝ)-j := by linarith
  have hu' : p*m ≤ j := by linarith
  have hv' : p*m ≤ (m:ℝ)-j := by linarith
  have hshift := shift (d := m) (k := j) hp (by decide : 2 ≤ 27)
    (by push_cast; exact hu) (by push_cast; exact hv)
  have hn' : (n:ℝ) ≤ gain L m j := by
    apply le_trans _ (abundant hp (by omega) hu' hv' htax)
    rw [mul_assoc] at h
    exact h.trans (mul_le_mul_of_nonneg_left hshift (by have := base_pos L; positivity))
  obtain ⟨B,test,_,hb,hf⟩ := traversal (recurrence hl') (range m) true
  rw [card_range] at hb
  have hroom : j+2*#B ≤ #(range m) := by
    rw [card_range]
    have hb' : (#B:ℝ)*L ≤ m := by exact_mod_cast (hb.symm ▸ Nat.div_mul_le_self m L)
    have h2 : (2:ℝ)*#B ≤ p*m := by
      nlinarith [mul_le_mul_of_nonneg_left hb' hp.le,
        mul_le_mul_of_nonneg_left hlp (Nat.cast_nonneg (α:=ℝ) #B)]
    exact_mod_cast (show (j:ℝ)+2*#B ≤ m by linarith)
  obtain ⟨X,Q,_,_,_,hq,r,hr,f,w,hw⟩ := hf j hroom
  rw [card_range] at hr
  have hnr : n ≤ r := by exact_mod_cast hn'.trans hr
  exact fold_cycle hn (by omega) hw _ (card_range m)
    (fun i hi => (hq _ _ (hw.atPt i hi).2).1)

end ATG.B.Dense
