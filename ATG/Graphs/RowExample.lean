module

public import ATG.Graphs.Diagonal

/-! One exceptional row, retaining just one edge. The price increase
over the complete rectangle is bounded by adjoining one summand. -/

@[expose] public section
noncomputable section
namespace ATG.Graphs

open ATG.A ATG.Types Filter Topology Real Finset
open scoped Classical

variable {f : Evaluation}

theorem rectangle_lower (I J : Type) [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    (hf : Both f) :
    log (Fintype.card I * (Fintype.card J:ℝ)) ≤
      fee f (Prod.fst : I × J → I) Prod.snd := by
  have he : marginal Prod.snd (flat (I × J)) = flat J := by
    have hi : (0:ℝ) < Fintype.card I := by positivity
    funext j
    rw [marginal,Fintype.sum_prod_type]
    simp [flat]
    field_simp
  have hi : Function.Injective (pair (Prod.fst : I × J → I) Prod.snd) := fun _ _ h => h
  have h := score_le_fee hf hi flat_law
  rw [score,flat_fst,he,flat_entropy,flat_entropy,flat_entropy,Fintype.card_prod,Nat.cast_mul,
    log_mul (by positivity) (by positivity)] at h
  rw [log_mul (by positivity) (by positivity)]
  linarith

abbrev Ordinary (k : ℕ) := Fin (k+1)
abbrev RowEdges (k : ℕ) := (Ordinary k × Side k) ⊕ Unit

def rowLeft (k : ℕ) : RowEdges k → Option (Ordinary k)
  | .inl z => some z.1
  | .inr _ => none

def rowRight (k : ℕ) : RowEdges k → Side k
  | .inl z => z.2
  | .inr _ => 0

def exceptional (k : ℕ) : RowEdges k → Bool
  | .inl _ => false
  | .inr _ => true

def largeSize (k : ℕ) := (orderSize k-1) * orderSize k

theorem large_pos (k : ℕ) : 0 < largeSize k :=
  mul_pos (sub_pos.mpr (order_gt k)) (by linarith [order_gt k])

theorem normal_card (k : ℕ) : (Fintype.card (Ordinary k):ℝ) = orderSize k - 1 := by
  simp [Ordinary,orderSize]
  ring

theorem row_holes (k : ℕ) : holes (RowEdges k) (Option (Ordinary k)) (Side k) =
    1/orderSize k * (1-1/orderSize k) := by
  rw [holes,Fintype.card_option,Fintype.card_sum,Fintype.card_prod,Fintype.card_unit,
    Nat.cast_add,Nat.cast_add,Nat.cast_mul,normal_card,order_card,Nat.cast_one,sub_add_cancel]
  have ha : 0 < orderSize k := by linarith [order_gt k]
  field_simp
  ring

theorem row_simple (k : ℕ) : Function.Injective (pair (rowLeft k) (rowRight k)) := by
  rintro (a|a) (b|b) h <;> simp [pair,rowLeft,rowRight] at *
  exact Prod.ext h.1 h.2

theorem row_lower (hf : Both f) (k : ℕ) :
    log (largeSize k) ≤ fee f (rowLeft k) (rowRight k) := by
  have h := rectangle_lower (Ordinary k) (Side k) hf
  rw [normal_card,order_card] at h
  exact h.trans (fee_le hf.1.1 hf.1.2 _ _ _ _ Sum.inl (fun _ _ he => Option.some.inj he)
    (fun _ _ he => he))

theorem row_cost (hf : Both f) (k : ℕ) :
    f (edges (rowLeft k) (rowRight k)) ≤ (largeSize k)^(2/3:ℝ)+1 := by
  let u : Ordinary k × Side k → Option (Ordinary k) := fun z => some z.1
  let v : Ordinary k × Side k → Side k := Prod.snd
  have ha : Function.Injective (pair u v) := by
    intro a b he
    have ht := congrArg Prod.snd he
    exact Prod.ext (Option.some.inj (congrArg Prod.fst he)) ht
  have hb : Complete u v := fun a b => ⟨(a.1,b.2),rfl,rfl⟩
  have ho := complete_value_le hf ha hb
  rw [Fintype.card_prod,Nat.cast_mul,normal_card,order_card] at ho
  let l : Unit → Option (Ordinary k) := fun _ => none
  let r : Unit → Side k := fun _ => 0
  have hh := complete_value_le hf (x:=l) (y:=r) (fun _ _ _ => Subsingleton.elim _ _)
    (fun _ _ => ⟨(),rfl,rfl⟩)
  rw [Fintype.card_unit,Nat.cast_one,one_rpow] at hh
  have he : edges (rowLeft k) (rowRight k) =
      ∑ b, partTensor (rowLeft k) (rowRight k) (exceptional k) b := by
    funext i e j
    cases h : exceptional k e <;> simp [partTensor,h]
  rw [he]
  apply (weighted_sum (by norm_num : (1:ℝ)/3 < 1) (original_weight.mpr hf.1) _ _).trans
  rw [Fintype.sum_bool,add_comm]
  apply add_le_add
  · apply le_trans _ ho
    apply part_bound hf.1.1.1
    rintro (a|a) he
    · exact ⟨a,rfl,rfl⟩
    simp [exceptional] at he
  apply le_trans _ hh
  apply part_bound hf.1.1.1
  rintro (a|a) he
  · simp [exceptional] at he
  exact ⟨a,rfl,rfl⟩


theorem row_gain (hf : Both f) (k : ℕ) :
    fee f (rowLeft k) (rowRight k) - log (largeSize k) ≤ (3/2:ℝ) / (largeSize k)^(2/3:ℝ) := by
  have hl := large_pos k
  have ht : 0 < (largeSize k)^(2/3:ℝ) := by positivity
  have h := log_le_log (edges_pos hf.1.1 hf.1.2 (rowLeft k) (rowRight k)) (row_cost hf k)
  have hg := log_le_sub_one_of_pos (div_pos (add_pos ht one_pos) ht)
  rw [log_div (by positivity) ht.ne',log_rpow hl,add_div,div_self ht.ne'] at hg
  rw [fee]
  rw [show (3/2:ℝ)/(largeSize k)^(2/3:ℝ) = 3/2*(1/(largeSize k)^(2/3:ℝ)) by ring]
  linarith only [h,hg]

theorem row_error (hf : Both f) (k : ℕ) :
    (fee f (rowLeft k) (rowRight k) - log (largeSize k)) * orderSize k ≤
      3*(orderSize k/2)^(-(1/3:ℝ)) := by
  have hq : 2 ≤ orderSize k := by unfold orderSize; linarith [(Nat.cast_nonneg (α:=ℝ) k)]
  have ht : 0 < orderSize k / 2 := by linarith
  have hr : (orderSize k / 2)^2 ≤ largeSize k := by unfold largeSize; nlinarith
  have he := rpow_le_rpow (sq_nonneg _) hr (by norm_num : (0:ℝ) ≤ 2/3)
  apply (mul_le_mul_of_nonneg_right (row_gain hf k) (by linarith : 0 ≤ orderSize k)).trans
  apply (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 3/2)
    (by positivity) he) (by linarith : 0 ≤ orderSize k)).trans_eq
  rw [← rpow_natCast_mul ht.le,show (2:ℕ)*(2/3:ℝ) = 1 + 1/3 by norm_num,rpow_add ht,rpow_one,
    rpow_neg ht.le]
  field_simp

theorem row_gain_zero (hf : Both f) :
    Tendsto (fun k => (fee f (rowLeft k) (rowRight k) - log (largeSize k)) * orderSize k)
      atTop (𝓝 0) := by
  have hu := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/3)).comp
    (order_grows.atTop_div_const (by norm_num : (0:ℝ)<2))).const_mul 3
  rw [mul_zero] at hu
  exact squeeze_zero (fun k => mul_nonneg (sub_nonneg.mpr (row_lower hf k))
    (by linarith [order_gt k])) (row_error hf) hu



theorem row_loss_identity (f : Evaluation) (k : ℕ) :
    loss f (rowLeft k) (rowRight k) / holes (RowEdges k) (Option (Ordinary k)) (Side k) =
      (-log (1-1/orderSize k)/(1/orderSize k) -
        (fee f (rowLeft k) (rowRight k) - log (largeSize k))*orderSize k) / (1-1/orderSize k) := by
  have ha : 0 < orderSize k := by linarith [order_gt k]
  have hb := sub_pos.mpr (order_gt k)
  have he : 1-1/orderSize k = (orderSize k-1)/orderSize k := by field_simp
  rw [row_holes,loss,Fintype.card_option,Nat.cast_add,Nat.cast_one,normal_card,sub_add_cancel,
    order_card,largeSize,he,log_div hb.ne' ha.ne',log_mul ha.ne' ha.ne',log_mul hb.ne' ha.ne']
  field_simp
  ring

theorem row_loss_limit (hf : Both f) :
    Tendsto (fun k => loss f (rowLeft k) (rowRight k) /
      holes (RowEdges k) (Option (Ordinary k)) (Side k)) atTop (𝓝 1) := by
  have h := log_loss_ratio inverse_order_pos inverse_order_lt inverse_order
  have ht := (h.sub (row_gain_zero hf)).div (inverse_order.const_sub 1) (by norm_num)
  rw [sub_zero,div_one] at ht
  exact ht.congr (fun k => (row_loss_identity f k).symm)

theorem row_holes_limit :
    Tendsto (fun k => holes (RowEdges k) (Option (Ordinary k)) (Side k)) atTop (𝓝 0) := by
  simp only [row_holes]
  have h := inverse_order.mul (inverse_order.const_sub 1)
  rw [zero_mul] at h
  exact h


end ATG.Graphs
