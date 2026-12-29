module

public import ATG.Graphs.DrawMean

/-! A first-order lower bound from samples containing a single missing
position. Samples with collisions are paid for by the second moment. -/

@[expose] public section
noncomputable section
namespace ATG.Graphs

open ATG.A ATG.Types Filter Topology Real Finset
open scoped Classical

variable {D : Type} [Fintype D] [DecidableEq D]

def credit (m : D → ℝ) (z : D) := m z - ∑ w, if w = z then 0 else m z * m w

theorem credit_unique {m : D → ℝ} (hm : ∀ z, m z = 0 ∨ m z = 1) {z : D}
    (h : 0 < credit m z) : ∀ w, m w = if w=z then 1 else 0 := by
  have hz : m z = 1 := (hm z).resolve_left (by
    intro he
    simp [credit,he] at h)
  intro w
  by_cases he : w = z
  · simp [he,hz]
  rw [ite_eq_right he]
  apply (hm w).resolve_right
  intro hw
  have hh := single_le_sum (f:=fun w => if w=z then (0:ℝ) else m z*m w)
    (fun i _ => by rcases hm i with hi|hi <;> simp [hz,hi]; split <;> norm_num) (mem_univ w)
  rw [ite_eq_right he,hz,hw,one_mul] at hh
  rw [credit,hz] at h
  linarith

theorem credit_bound {m : D → ℝ} (hm : ∀ z, m z = 0 ∨ m z = 1) {r u : ℝ}
    (hr : 0 ≤ r) (hu : 0 ≤ u)
    (hs : ∀ z, (∀ w, m w = if w=z then 1 else 0) → u = r) :
    r * (∑ z, credit m z) ≤ u := by
  by_cases h : ∃ z, 0 < credit m z
  · obtain ⟨z,hz⟩ := h
    have he := credit_unique hm hz
    rw [hs z he,sum_eq_single z]
    · have ht : ∀ w, (if w=z then 0 else m z * m w) = 0 := by
        intro w
        by_cases hw : w=z <;> simp [hw,he w]
      simp only [credit,ht,sum_const_zero]
      simp [he z]
    · intro w _ hw
      simp [credit,he w,hw]
    simp
  exact (mul_nonpos_of_nonneg_of_nonpos hr (sum_nonpos (fun z _ =>
    le_of_not_gt (fun hz => h ⟨z,hz⟩)))).trans hu

variable {L E I J : Type} [Fintype L] [DecidableEq L] [Fintype E] [Fintype I] [Fintype J]
  {f : Evaluation} {x : E → I} {y : E → J}

theorem square_credit (hf : Both f) (hi : Function.Injective (pair x y))
    (hl : 1 < sideLength L) (s : L → I) (t : L → J) :
    squareRate f L * (∑ z, credit (fun w => hit x y w s t) z) ≤
      weightedGain f x y (drawWeight x y s t) := by
  apply credit_bound (fun z => cellMiss_binary x y _ _) (square_nonneg hf hl)
    (weighted_nonneg hf _ _ (fun _ => by unfold drawWeight; positivity))
  rintro ⟨a,b⟩ h
  exact single_price hf hi hl (a:=a) (b:=b) h

variable [Nonempty E] [Nonempty I] [Nonempty J]

theorem credit_mean (hi : Function.Injective (pair x y)) (h : 0 < holes E I J) (z : L × L) :
    holes E I J * (1-(sideLength L)^2 * scatter x y) ≤
      drawMean (fun s t => credit (fun w => hit x y w s t) z) := by
  let g := fun w s t => if w=z then 0 else hit x y z s t * hit x y w s t
  have hh (w : L × L) : drawMean (g w) ≤ holes E I J * scatter x y := by
    by_cases he : w=z
    · simp [drawMean,g,he]
      exact mul_nonneg h.le ((by positivity : 0 ≤ 2 * holes E I J).trans (scatter_lower h x y))
    simpa only [g,ite_eq_right he] using hit_two hi h z w (Ne.symm he)
  change _ ≤ drawMean (fun s t => hit x y z s t - ∑ w, g w s t)
  rw [drawMean_sub,hit_mean hi,drawMean_sum]
  have ht := sum_le_sum (s:=univ) fun w _ => hh w
  simp only [sum_const,card_univ,Fintype.card_prod,nsmul_eq_mul,Nat.cast_mul] at ht
  unfold sideLength
  linarith only [ht]


theorem sample_estimate (L : Type) [Fintype L] [DecidableEq L] [Nonempty L]
    (hf : Both f) (hi : Function.Injective (pair x y)) (h : 0 < holes E I J)
    (hl : 1 < sideLength L) :
    squareRate f L * (1-(sideLength L)^2 * scatter x y) ≤ gain f x y (flat E) / holes E I J := by
  have hu := (drawMean_le (square_credit hf hi hl)).trans (draw_bound L hf x y)
  rw [drawMean_mul,drawMean_sum] at hu
  have hc := sum_le_sum (s:=univ) fun z _ => credit_mean hi h (z : L × L)
  have hh := (mul_le_mul_of_nonneg_left hc (square_nonneg hf hl)).trans hu
  simp only [sum_const,card_univ,Fintype.card_prod,nsmul_eq_mul,Nat.cast_pow,← pow_two] at hh
  change squareRate f L * ((sideLength L)^2 * _) ≤ (sideLength L)^2 * _ * _ at hh
  rw [le_div_iff₀ h]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos (by linarith : 0 < sideLength L))
  have hg := mul_nonneg (mul_nonneg (sq_nonneg (sideLength L)) h.le)
    (gain_nonneg hf x y (flat_law (E:=E)))
  linarith only [hg,hh]


end ATG.Graphs
