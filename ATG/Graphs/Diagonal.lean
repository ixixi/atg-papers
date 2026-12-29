module

public import ATG.Graphs.Near

/-! Deleting a perfect matching. The graph size is indexed by
q = k + 2 to keep the edge set nonempty. -/

@[expose] public section
noncomputable section
namespace ATG.Graphs

open ATG.A ATG.Types Filter Topology Real Finset
open scoped Classical

variable {f : Evaluation}

abbrev Side (k : ℕ) := Fin (k+2)
abbrev OffDiag (k : ℕ) := {p : Side k × Side k // p.1 ≠ p.2}

def diagLeft (k : ℕ) (e : OffDiag k) := e.val.1
def diagRight (k : ℕ) (e : OffDiag k) := e.val.2
def orderSize (k : ℕ) := (k:ℝ)+2

theorem order_gt (k : ℕ) : 1 < orderSize k := by unfold orderSize; linarith [(Nat.cast_nonneg (α:=ℝ) k)]

theorem order_card (k : ℕ) : (Fintype.card (Side k):ℝ) = orderSize k := by simp [orderSize,Side]

theorem order_grows : Tendsto orderSize atTop atTop :=
  tendsto_atTop_mono (fun _ => le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 2))
    tendsto_natCast_atTop_atTop

theorem diag_nonempty (k : ℕ) : Nonempty (OffDiag k) :=
  ⟨⟨(⟨0,by omega⟩,⟨1,by omega⟩),fun he => Nat.zero_ne_one (congrArg Fin.val he)⟩⟩

theorem diag_simple (k : ℕ) : Function.Injective (pair (diagLeft k) (diagRight k)) :=
  fun _ _ he => Subtype.ext he

theorem diag_miss (k : ℕ) (i j : Side k) :
    cellMiss (diagLeft k) (diagRight k) i j = if i=j then 1 else 0 := by
  by_cases he : i=j
  · have hn : ¬supportOf (diagLeft k) (diagRight k) i j := by
      rintro ⟨e,rfl,rfl⟩
      exact e.property he
    rw [cellMiss,ite_eq_right hn,ite_eq_left he]
  have hy : supportOf (diagLeft k) (diagRight k) i j := ⟨⟨(i,j),he⟩,rfl,rfl⟩
  simp [cellMiss,he,hy]

theorem diag_rows (k : ℕ) (i : Side k) : rowMiss (Side k) (diagLeft k) i = 1/orderSize k := by
  rw [← miss_mean (diag_simple k)]
  simp only [diag_miss,flat,order_card]
  simp [mul_ite,one_div]

theorem diag_cols (k : ℕ) (i : Side k) : rowMiss (Side k) (diagRight k) i = 1/orderSize k := by
  rw [← miss_mean (swapped_simple (diag_simple k))]
  simp only [cellMiss_flip (diagRight k) (diagLeft k),diag_miss,flat,order_card]
  simp [mul_ite,one_div]

theorem diag_holes (k : ℕ) : holes (OffDiag k) (Side k) (Side k) = 1/orderSize k := by
  have := diag_nonempty k
  rw [← row_average (Side k) (diagLeft k)]
  simp only [diag_rows,← sum_mul,(flat_law (E:=Side k)).2,one_mul]

theorem diag_scatter (k : ℕ) : scatter (diagLeft k) (diagRight k) = 2/orderSize k := by
  simp only [scatter,meanSquare,diag_holes,diag_rows,diag_cols,← sum_mul,
    (flat_law (E:=Side k)).2,one_mul]
  have h : 0 < orderSize k := by linarith [order_gt k]
  field_simp
  ring

theorem diag_loss (hf : Both f) :
    Tendsto (fun k => loss f (diagLeft k) (diagRight k) / (1/orderSize k)) atTop
      (𝓝 (coefficient f)) := by
  have : ∀ k, Nonempty (OffDiag k) := diag_nonempty
  have hs : Tendsto (fun k => scatter (diagLeft k) (diagRight k)) atTop (𝓝 0) := by
    simp only [diag_scatter]
    exact tendsto_const_nhds.div_atTop order_grows
  have hh (k : ℕ) : 0 < holes (OffDiag k) (Side k) (Side k) := by
    rw [diag_holes]
    exact one_div_pos.mpr (by linarith [order_gt k])
  simpa only [diag_holes] using first_order hf diag_simple hh hs


theorem log_loss_ratio {r : ℕ → ℝ} (hr : ∀ k, 0 < r k) (hr' : ∀ k, r k < 1)
    (ht : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun k => -log (1-r k)/r k) atTop (𝓝 1) := by
  have hu := (tendsto_const_nhds (x:=(1:ℝ))).div (ht.const_sub 1) (by norm_num)
  rw [sub_zero,one_div,inv_one] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · exact Eventually.of_forall fun k => (le_div_iff₀ (hr k)).mpr
      (by linarith only [log_le_sub_one_of_pos (sub_pos.mpr (hr' k))])
  refine Eventually.of_forall fun k => ?_
  rw [div_le_iff₀ (hr k),Pi.div_apply,div_mul_eq_mul_div,one_mul]
  simpa only [sub_sub_cancel] using neg_log_le (sub_pos.mpr (hr' k))

theorem inverse_order : Tendsto (fun k => 1/orderSize k) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop order_grows

theorem inverse_order_pos (k : ℕ) : 0 < 1/orderSize k :=
  one_div_pos.mpr (by linarith [order_gt k])

theorem inverse_order_lt (k : ℕ) : 1/orderSize k < 1 :=
  (div_lt_one (by linarith [order_gt k] : 0 < orderSize k)).mpr (order_gt k)

theorem diag_identity (f : Evaluation) (k : ℕ) :
    (orderSize k - 1) * (fee f (diagLeft k) (diagRight k) -
      log ((orderSize k)^3 * (orderSize k-1))/2) =
    (1-1/orderSize k) * ((-log (1-1/orderSize k)/(1/orderSize k))/2 -
      loss f (diagLeft k) (diagRight k) / (1/orderSize k)) := by
  have ha : 0 < orderSize k := by linarith [order_gt k]
  have hb := sub_pos.mpr (order_gt k)
  have he : 1-1/orderSize k = (orderSize k-1)/orderSize k := by field_simp
  rw [loss,order_card,he,log_mul (by positivity) hb.ne',log_pow,
    log_div hb.ne' ha.ne',log_mul ha.ne' ha.ne']
  field_simp
  ring

theorem diagonal_limit (hf : Both f) :
    Tendsto (fun k => (orderSize k - 1) * (fee f (diagLeft k) (diagRight k) -
      log ((orderSize k)^3 * (orderSize k-1))/2)) atTop (𝓝 (alpha f)) := by
  have ht := log_loss_ratio inverse_order_pos inverse_order_lt inverse_order
  have hh := (inverse_order.const_sub 1).mul ((ht.div_const 2).sub (diag_loss hf))
  rw [sub_zero,one_mul,coefficient,sub_sub_cancel] at hh
  exact hh.congr (fun k => (diag_identity f k).symm)


end ATG.Graphs
