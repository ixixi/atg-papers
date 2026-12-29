module

public import ATG.Graphs.Sampling

/-! Separating the row, column and disjoint contributions to the second moment. -/

@[expose] public section
noncomputable section
namespace ATG.Graphs

open ATG.A ATG.Types Filter Topology Real Finset Equiv
open scoped Classical

variable {L E I J : Type} [Fintype L] [DecidableEq L] [Fintype E] [Fintype I] [Fintype J]
  [Nonempty E] [Nonempty I] [Nonempty J] {f : Evaluation} {x : E → I} {y : E → J}

theorem pair_cols (hi : Function.Injective (pair x y)) (a b c d : L) (h : b ≠ d) :
    drawMean (fun s t => hit x y (a,b) s t * hit x y (c,d) s t) =
      if c=a then meanSquare J x else (holes E I J)^2 := by
  have he (s : L → I) := independent_two (flat_law (E:=J)) h
    (cellMiss x y (s a)) (cellMiss x y (s c))
  simp only [drawMean,hit,he,miss_mean hi]
  by_cases ha : c=a
  · subst c
    simpa only [meanSquare,← pow_two,ite_true] using (independent_term L (flat_law (E:=I)) a
      (fun i => (rowMiss J x i)^2))
  rw [independent_two (flat_law (E:=I)) (Ne.symm ha) (rowMiss J x) (rowMiss J x),
    row_average,← pow_two,ite_eq_right ha]

theorem credit_exact (hi : Function.Injective (pair x y)) (h : 0 < holes E I J) (z : L × L) :
    drawMean (fun s t => credit (fun w => hit x y w s t) z) =
    holes E I J * (1-(sideLength L-1)*scatter x y-(sideLength L-1)^2*holes E I J) := by
  obtain ⟨a,b⟩ := z
  let g := fun w s t => if w=(a,b) then 0 else hit x y (a,b) s t * hit x y w s t
  have hh (c d : L) : drawMean (g (c,d)) =
      if c=a then (if d=b then 0 else meanSquare J x)
      else if d=b then meanSquare I y else (holes E I J)^2 := by
    by_cases hd : d=b
    · subst d
      by_cases hc : c=a
      · simp [drawMean,g,hc]
      simp only [g,Prod.mk.injEq,hc,false_and,ite_false,ite_true]
      rw [drawMean_flip]
      simp only [hit,cellMiss_flip x y]
      exact (pair_cols (swapped_simple hi) b a b c (Ne.symm hc)).trans (ite_eq_left rfl)
    simp only [g,Prod.mk.injEq,hd,and_false,ite_false]
    exact pair_cols hi a b c d (Ne.symm hd)
  change drawMean (fun s t => hit x y (a,b) s t - ∑ w, g w s t) = _
  rw [drawMean_sub,hit_mean hi,drawMean_sum,Fintype.sum_prod_type]
  have aux (i : L) (x y : ℝ) : ∑ d, (if d=i then x else y) = x + (sideLength L - 1)*y := by
    rw [show (fun d => if d=i then x else y) = fun d => (if d=i then x-y else 0)+y by
      funext d; split <;> ring]
    simp [sum_add_distrib,sideLength]
    ring
  have he (c : L) : ∑ d, drawMean (g (c,d)) =
      if c=a then (sideLength L-1)*meanSquare J x else
        meanSquare I y+(sideLength L-1)*(holes E I J)^2 := by
    simp only [hh]
    by_cases hc : c=a <;> simp only [hc,ite_true,ite_false,aux,zero_add]
  simp only [he]
  rw [aux]
  have hx := congrArg ((sideLength L - 1) * ·) (scatter_identity h x y)
  linarith only [hx]

theorem sample_refined (L : Type) [Fintype L] [DecidableEq L] [Nonempty L]
    (hf : Both f) (hi : Function.Injective (pair x y)) (h : 0 < holes E I J)
    (hl : 1 < sideLength L) :
    squareRate f L / (1-holes E I J) *
      max 0 (1-(sideLength L-1)*scatter x y-(sideLength L-1)^2*holes E I J) ≤
      gain f x y (flat E) / holes E I J := by
  have hu := (drawMean_le (square_credit hf hi hl)).trans (draw_bound L hf x y)
  rw [drawMean_mul,drawMean_sum] at hu
  simp only [credit_exact hi h,sum_const,card_univ,Fintype.card_prod,nsmul_eq_mul,Nat.cast_pow,
    ← pow_two] at hu
  change squareRate f L * ((sideLength L)^2 * _) ≤ (sideLength L)^2 * _ * _ at hu
  have hd := sub_pos.mpr (holes_lt E I J)
  rw [mul_max_of_nonneg _ _ (div_nonneg (square_nonneg hf hl) hd.le),mul_zero,max_le_iff]
  refine ⟨div_nonneg (gain_nonneg hf _ _ flat_law) h.le,?_⟩
  rw [div_mul_eq_mul_div,div_le_div_iff₀ hd h]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos (by linarith : 0 < sideLength L))
  linarith only [hu]

end ATG.Graphs
