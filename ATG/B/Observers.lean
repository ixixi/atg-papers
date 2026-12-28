module

public import ATG.B.Value
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Fixed-target filtering by a finite nonempty family of observers. -/

@[expose] public section
noncomputable section

namespace ATG.B.Observers

open ATG.Types Finset Real
open scoped Classical

variable {H E : Type*} [Fintype H] {I : H → Type*}
  {L : (i : H) → E → I i} {p q r : E → ℝ} {s t : ℝ}

/-- Each observer may use its own alphabet. -/
def feasible (L : (i : H) → E → I i) (q p : E → ℝ) : Set ℝ :=
  {s | s ∈ Set.Icc (0 : ℝ) 1 ∧ ∃ a : (i : H) → I i → ℝ, (∀ i, Valid (a i)) ∧
    ∀ e, p e * ∏ i, a i (L i e) = s * q e}

def value (L : (i : H) → E → I i) (q p : E → ℝ) := sSup (feasible L q p)

theorem feasible_compact (L : (i : H) → E → I i) (q p : E → ℝ) :
    IsCompact (feasible L q p) := by
  let X := (i : H) → I i → ℝ
  let C := Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0:X) 1
  let D : Set (ℝ × X) := {x | ∀ e, p e * ∏ i, x.2 i (L i e) = x.1 * q e}
  have hc : IsCompact C := isCompact_Icc.prod isCompact_Icc
  have hd : IsClosed D := by
    unfold D
    rw [Set.ofPred_forall]
    refine isClosed_iInter fun e => isClosed_eq (continuous_const.mul ?_)
      (continuous_fst.mul continuous_const)
    exact continuous_finsetProd _ fun i _ =>
      (continuous_apply _).comp ((continuous_apply i).comp continuous_snd)
  have he : feasible L q p = Prod.fst '' (C ∩ D) := by
    ext s
    constructor
    · rintro ⟨hs,a,ha,h⟩
      exact ⟨(s,a),⟨⟨hs,⟨fun i j => (ha i j).1,fun i j => (ha i j).2⟩⟩,h⟩,rfl⟩
    · rintro ⟨⟨s,a⟩,⟨⟨hs,ha⟩,h⟩,rfl⟩
      exact ⟨hs,a,fun i j => ⟨ha.1 i j,ha.2 i j⟩,h⟩
  rw [he]
  exact (hc.inter_right hd).image continuous_fst

omit [Fintype H] in
theorem test_bounds {a : (i : H) → I i → ℝ} (ha : ∀ i, Valid (a i))
    (L : (i : H) → E → I i) (S : Finset H) (e : E) :
    (∏ i ∈ S, a i (L i e)) ∈ Set.Icc (0:ℝ) 1 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [prod_insert hi]
    exact ⟨mul_nonneg (ha i _).1 ih.1,
      (mul_le_of_le_one_right (ha i _).1 ih.2).trans (ha i _).2⟩

variable [Nonempty H]

theorem zero_feasible : 0 ∈ feasible L q p := by
  obtain ⟨i⟩ := ‹Nonempty H›
  refine ⟨by simp, fun _ _ => 0,fun _ _ => by simp,fun e => ?_⟩
  rw [prod_eq_zero (mem_univ i) (by rfl),mul_zero,zero_mul]

theorem optimum (L : (i : H) → E → I i) (q p : E → ℝ) :
    IsGreatest (feasible L q p) (value L q p) := by
  have h := feasible_compact L q p
  exact ⟨h.sSup_mem ⟨0,zero_feasible⟩,fun _ hs => le_csSup h.bddAbove hs⟩

theorem value_self (L : (i : H) → E → I i) (q : E → ℝ) :
    value L q q = 1 :=
  le_antisymm (optimum L q q).1.1.2
    ((optimum L q q).2 ⟨by simp,fun _ _ => 1,fun _ _ => by simp,by simp⟩)

variable [Fintype E]

omit [Nonempty H] in
theorem mass_bound (hp : p ∈ laws E) (hq : q ∈ laws E) {a : (i : H) → I i → ℝ}
    (ha : ∀ i, Valid (a i)) (h : ∀ e, p e * ∏ i, a i (L i e) = s * q e) :
    (∑ e, p e * ∏ i, a i (L i e)) = s ∧ s ≤ 1 := by
  have he : (∑ e, p e * ∏ i, a i (L i e)) = s := by
    simp only [h,← mul_sum,hq.2,mul_one]
  refine ⟨he,?_⟩
  calc
    s = _ := he.symm
    _ ≤ ∑ e, p e := sum_le_sum fun e _ =>
      mul_le_of_le_one_right (hp.1 e) (test_bounds ha L univ e).2
    _ = 1 := hp.2

omit [Fintype H] [Nonempty H] in
/-- Normalize after the first test, then apply the remaining tests. -/
theorem transfer_subset {F : (E → ℝ) → ℝ} (hF : ∀ w ∈ laws E, 0 ≤ F w)
    (hc : ∀ i, MarginalConcave (L i) F) (hq : q ∈ laws E)
    {a : (i : H) → I i → ℝ} (ha : ∀ i, Valid (a i))
    (S : Finset H) (hp : p ∈ laws E) (hs : 0 < s)
    (h : ∀ e, p e * ∏ i ∈ S, a i (L i e) = s * q e) : s * F q ≤ F p := by
  induction S using Finset.induction_on generalizing p s with
  | empty =>
    have he : s = 1 := by
      calc
        s = ∑ e, s * q e := by rw [← mul_sum,hq.2,mul_one]
        _ = 1 := by simp only [← h,prod_empty,mul_one,hp.2]
    rw [he] at h ⊢
    simp only [prod_empty,mul_one,one_mul] at h
    rw [funext h,one_mul]
  | @insert i S hi ih =>
    simp only [prod_insert hi,← mul_assoc] at h
    let u := ∑ e, p e * a i (L i e)
    have hu : 0 < u := by
      refine hs.trans_le ?_
      calc
        s = ∑ e, p e * a i (L i e) * ∏ j ∈ S, a j (L j e) := by
          simp only [h,← mul_sum,hq.2,mul_one]
        _ ≤ u := sum_le_sum fun e _ => mul_le_of_le_one_right
          (mul_nonneg (hp.1 e) (ha i _).1) (test_bounds ha L S e).2
    let w := fun e => p e * a i (L i e) / u
    have hw : w ∈ laws E := by
      refine ⟨fun e => div_nonneg (mul_nonneg (hp.1 e) (ha i _).1) hu.le,?_⟩
      simp only [w,div_eq_mul_inv,← sum_mul]
      exact mul_inv_cancel₀ hu.ne'
    have h1 := one_test hp (ha i) hw hu
      (fun e => (mul_div_cancel₀ _ hu.ne').symm) hF (hc i)
    have h2 := ih hw (div_pos hs hu) (fun e => by
      unfold w
      rw [div_mul_eq_mul_div,h,div_mul_eq_mul_div])
    exact le_trans (by simpa only [← mul_assoc,mul_div_cancel₀ _ hu.ne'] using
      mul_le_mul_of_nonneg_left h2 hu.le) h1

omit [Nonempty H] in
theorem transfer (hp : p ∈ laws E) (hq : q ∈ laws E) (hs : s ∈ feasible L q p)
    {F : (E → ℝ) → ℝ} (hF : ∀ w ∈ laws E, 0 ≤ F w) (hc : ∀ i, MarginalConcave (L i) F) :
    s * F q ≤ F p := by
  obtain ⟨hs,a,ha,h⟩ := hs
  rcases hs.1.eq_or_lt with he | hs
  · rw [← he,zero_mul]
    exact hF _ hp
  exact transfer_subset hF hc hq ha univ hp hs h

end ATG.B.Observers
