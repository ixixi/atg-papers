module

public import ATG.Graphs.Join

/-! Two-sided estimates of mutual information on three edges. -/

@[expose] public section
noncomputable section
namespace ATG.Graphs

open ATG.A ATG.Types ATG.B.Cycle Filter Topology Real Finset Equiv
open scoped Classical

variable {x y : ℝ} {f : Evaluation}

def three (x y : ℝ) (a : Bool × Bool) : ℝ := cell (1-x-y) x y a.1 a.2

def threeInfo (x y : ℝ) := information Prod.fst Prod.snd (three x y)

def threeGain (f : Evaluation) (x y : ℝ) := gain f Prod.fst Prod.snd (three x y)

def threeDeficit (f : Evaluation) (x y : ℝ) := deficit f Prod.fst Prod.snd (three x y)

theorem three_law (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : x+y ≤ 1) :
    three x y ∈ laws (Bool × Bool) := by
  constructor
  · rintro ⟨_|_,_|_⟩ <;> simp only [three,cell] <;> linarith
  simp [Fintype.sum_prod_type,three,cell]

theorem three_fst (x y : ℝ) (i : Bool) :
    marginal Prod.fst (three x y) i = if i then x else 1-x := by
  cases i <;> simp [marginal,three,cell,Fintype.sum_prod_type]

theorem three_snd (x y : ℝ) (j : Bool) :
    marginal Prod.snd (three x y) j = if j then y else 1-y := by
  cases j <;> simp [marginal,three,cell,Fintype.sum_prod_type]
  ring

theorem three_joint (x y : ℝ) :
    marginal (pair Prod.fst Prod.snd) (three x y) = three x y := by
  funext a
  rw [marginal,sum_eq_single a]
  · simp [pair]
  · intro d _ hd
    exact ite_eq_right hd
  · simp

theorem three_info_eq (x y : ℝ) :
    threeInfo x y = (1-x-y) * log (1-x-y) - (1-x) * log (1-x) - (1-y) * log (1-y) := by
  rw [threeInfo,information,three_joint,entropy_eq,entropy_eq,entropy_eq]
  simp [Fintype.sum_prod_type,three_fst,three_snd,three,cell]
  ring

theorem three_info_log (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : x+y < 1) :
    threeInfo x y =
      - x * log (1-y) - y * log (1-x) - (1-x-y) * log (1+x*y/(1-x-y)) := by
  have hx' : 0 < 1-x := by linarith
  have hy' : 0 < 1-y := by linarith
  have hz' : 0 < 1-x-y := by linarith
  have he : 1+x*y/(1-x-y) = (1-x)*(1-y)/(1-x-y) := by field_simp; ring
  rw [three_info_eq,he,log_div (by positivity) hz'.ne',log_mul hx'.ne' hy'.ne']
  ring


theorem three_info_lower (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : x+y < 1) :
    x*y ≤ threeInfo x y := by
  have hx' : 0 < 1-x := by linarith
  have hy' : 0 < 1-y := by linarith
  have hz' : 0 < 1-x-y := by linarith
  have h₁ := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hx') hy
  have h₂ := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hy') hx
  have h₃ := mul_le_mul_of_nonneg_left
    (log_le_sub_one_of_pos (show 0 < 1+x*y/(1-x-y) by positivity)) hz'.le
  rw [add_sub_cancel_left,mul_div_cancel₀ _ hz'.ne'] at h₃
  rw [three_info_log hx hy hz]
  linarith

theorem neg_log_le {t : ℝ} (ht : 0 < t) : - log t ≤ (1-t)/t := by
  have h := log_le_sub_one_of_pos (inv_pos.mpr ht)
  rw [log_inv] at h
  exact h.trans_eq (by field_simp)

theorem three_info_upper (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : x+y < 1) :
    threeInfo x y ≤ x*y/((1-x)*(1-y)) := by
  have hx' : 0 < 1-x := by linarith
  have hy' : 0 < 1-y := by linarith
  have hz' : 0 < 1-x-y := by linarith
  have h₁ := mul_le_mul_of_nonneg_left (neg_log_le hx') hy
  have h₂ := mul_le_mul_of_nonneg_left (neg_log_le hy') hx
  have h₃ := mul_le_mul_of_nonneg_left
    (neg_log_le (show 0 < 1+x*y/(1-x-y) by positivity)) hz'.le
  rw [three_info_log hx hy hz]
  refine le_trans ?_ (le_of_eq (show x*((1-(1-y))/(1-y)) + y*((1-(1-x))/(1-x)) +
    (1-x-y)*((1-(1+x*y/(1-x-y)))/(1+x*y/(1-x-y))) = x*y/((1-x)*(1-y)) from ?_))
  · linarith
  have h : 1+x*y/(1-x-y) = (1-x)*(1-y)/(1-x-y) := by field_simp; ring
  rw [h]
  field_simp
  ring

theorem three_info_bound (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : x+y < 1) :
    threeInfo x y ≤ x*y/(1-x-y) := by
  apply (three_info_upper hx hy hz).trans
  exact div_le_div_of_nonneg_left (by positivity) (by linarith) (by nlinarith)

theorem three_bounds (hf : Both f) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : x+y ≤ 1) :
    0 ≤ threeGain f x y ∧ threeGain f x y ≤ threeInfo x y / 2 :=
  ⟨gain_nonneg hf _ _ (three_law hx hy hz),gain_le hf _ _ (three_law hx hy hz)⟩

theorem three_reverse (hf : Both f) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : x+y ≤ 1) :
    threeGain (reverseSites f) y x = threeGain f x y := by
  have he : marginal Prod.swap (three x y) = three y x := by
    funext ⟨i,j⟩
    cases i <;> cases j <;> simp [marginal,three,Fintype.sum_prod_type,cell]
    ring
  rw [threeGain,threeGain,← he,gain_push (both_reverse hf).1.1 (both_reverse hf).1.2 _ _ _ (three_law hx hy hz)]
  exact gain_reverse f _ _ _

end ATG.Graphs
