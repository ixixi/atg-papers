module

public import ATG.Graphs.Loss

/-! Concentration is necessary for first-order equality when the
loss coefficient is positive. -/

@[expose] public section
noncomputable section
namespace ATG.Graphs

open ATG.A ATG.Types Filter Topology Real Finset
open scoped Classical

variable {f : Evaluation}

section Finite

variable {E I J : Type} [Fintype E] [Fintype I] [Fintype J] [Nonempty E] [Nonempty I] [Nonempty J]
  {x : E → I} {y : E → J}

theorem loss_ratio_lower (hf : Both f) (hi : Function.Injective (pair x y)) (h : 0 < holes E I J) :
    coefficient f + coefficient f / 16 * (scatter x y - 2*holes E I J) ≤
      loss f x y / holes E I J := by
  rw [le_div_iff₀ h]
  apply le_trans _ (loss_variance hf hi h)
  have hl : holes E I J ≤ -log (1-holes E I J) := by
    linarith only [log_le_sub_one_of_pos (sub_pos.mpr (holes_lt E I J))]
  linarith only [mul_le_mul_of_nonneg_left hl (coefficient_bounds hf).1]

theorem loss_ratio_basic (hf : Both f) (hi : Function.Injective (pair x y)) (h : 0 < holes E I J) :
    coefficient f ≤ loss f x y / holes E I J := by
  apply le_trans _ (loss_ratio_lower hf hi h)
  exact le_add_of_nonneg_right (mul_nonneg (by have := (coefficient_bounds hf).1; positivity)
    (sub_nonneg.mpr (scatter_lower h x y)))

theorem loss_ratio_upper (hf : Both f) (hi : Function.Injective (pair x y)) (h : 0 < holes E I J) :
    loss f x y / holes E I J ≤ 1 / (2*(1-holes E I J)) +
      scatter x y / (2*(1-holes E I J)^2) - gain f x y (flat E) / holes E I J := by
  rw [div_le_iff₀ h]
  apply (loss_uniform hf hi h).trans
  have hw := sub_pos.mpr (holes_lt E I J)
  have hl := neg_log_le hw
  rw [sub_sub_cancel] at hl
  rw [sub_mul,div_mul_cancel₀ _ h.ne',add_mul,div_mul_eq_mul_div,div_mul_eq_mul_div,one_mul,
    mul_comm (scatter x y)]
  simp only [div_mul_eq_div_div_swap]
  linarith

end Finite

variable {E I J : ℕ → Type} [∀ k, Fintype (E k)] [∀ k, Fintype (I k)] [∀ k, Fintype (J k)]
  [∀ k, Nonempty (E k)] [∀ k, Nonempty (I k)] [∀ k, Nonempty (J k)]
  {x : ∀ k, E k → I k} {y : ∀ k, E k → J k}

theorem holes_tendsto (h : ∀ k, 0 < holes (E k) (I k) (J k))
    (hs : Tendsto (fun k => scatter (x k) (y k)) atTop (𝓝 0)) :
    Tendsto (fun k => holes (E k) (I k) (J k)) atTop (𝓝 0) := by
  have hu := hs.div_const 2
  rw [zero_div] at hu
  exact squeeze_zero (fun k => (h k).le)
    (fun k => by linarith only [scatter_lower (h k) (x k) (y k)]) hu

theorem scatter_necessary (hf : Both f) (hc : 0 < coefficient f)
    (hi : ∀ k, Function.Injective (pair (x k) (y k))) (h : ∀ k, 0 < holes (E k) (I k) (J k))
    (hr : Tendsto (fun k => holes (E k) (I k) (J k)) atTop (𝓝 0))
    (hl : Tendsto (fun k => loss f (x k) (y k) / holes (E k) (I k) (J k)) atTop
      (𝓝 (coefficient f))) :
    Tendsto (fun k => scatter (x k) (y k)) atTop (𝓝 0) := by
  have hu := ((hl.sub_const (coefficient f)).div_const (coefficient f / 16)).add (hr.const_mul 2)
  rw [sub_self,zero_div,mul_zero,add_zero] at hu
  apply squeeze_zero _ _ hu
  · intro k
    exact (by have := h k; positivity : 0 ≤ 2*holes (E k) (I k) (J k)).trans
      (scatter_lower (h k) (x k) (y k))
  intro k
  rw [← sub_le_iff_le_add,le_div_iff₀ (show 0 < coefficient f / 16 by positivity)]
  linarith only [loss_ratio_lower hf (hi k) (h k)]

end ATG.Graphs
