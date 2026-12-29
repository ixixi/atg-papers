module

public import ATG.Graphs.Weighted

/-! Independent draws with replacement from both vertex sets.
Weights count all copies of a sampled label. -/

@[expose] public section
noncomputable section
namespace ATG.Graphs

open ATG.A ATG.Types Filter Topology Real Finset
open scoped Classical

variable {L E I J : Type} [Fintype L] [DecidableEq L] [Fintype E] [Fintype I] [Fintype J]
  {f : Evaluation}

theorem independent_two {p : I → ℝ} (hp : p ∈ laws I) {a b : L} (h : a ≠ b)
    (g k : I → ℝ) :
    ∑ w, independent L p w * (g (w a) * k (w b)) =
      (∑ i, p i * g i) * (∑ i, p i * k i) := by
  let u := fun j i => p i * ((if j = a then g i else 1) * (if j = b then k i else 1))
  have he (w : L → I) : independent L p w * (g (w a) * k (w b)) = ∏ j, u j (w j) := by
    simp only [u,independent,prod_mul_distrib]
    simp
  simp only [he]
  rw [← Fintype.prod_sum u,← prod_erase_mul _ _ (mem_univ b)]
  rw [prod_eq_single a]
  · simp [u,h,Ne.symm h]
  · intro j hj hj'
    simp [u,hj',(mem_erase.mp hj).1,hp.2]
  simp [h]

omit [DecidableEq L] [Fintype I] in
theorem tally_indicator (w : L → I) (i : I) :
    (tally w i:ℝ) = ∑ a, if w a = i then (1:ℝ) else 0 := by
  rw [tally,Fintype.card_subtype,← sum_filter]
  simp

theorem draw_tally (L : Type) [Fintype L] [DecidableEq L] [Nonempty I] (i : I) :
    ∑ w, independent L (flat I) w * (tally w i:ℝ) = (Fintype.card L:ℝ)/Fintype.card I := by
  simp only [tally_indicator,mul_sum]
  rw [sum_comm]
  have he (a : L) := independent_term L (flat_law (E:=I)) a (fun j => if j = i then (1:ℝ) else 0)
  simp only [he]
  simp [flat,mul_ite,div_eq_mul_inv]

def drawWeight (x : E → I) (y : E → J) (s : L → I) (t : L → J) (e : E) : ℝ :=
  (tally s (x e):ℝ) * tally t (y e)

theorem counting_gain [Nonempty E] (f : Evaluation) (x : E → I) (y : E → J) :
    weightedGain f x y (fun _ => 1) = Fintype.card E * gain f x y (flat E) := by
  have he : normalized (fun _ : E => 1) = flat E := by ext; simp [normalized,total,flat,one_div]
  simp [weightedGain,he,total]

theorem draw_bound (L : Type) [Fintype L] [DecidableEq L] [Nonempty L]
    [Nonempty E] [Nonempty I] [Nonempty J] (hf : Both f) (x : E → I) (y : E → J) :
    (∑ s, independent L (flat I) s *
      ∑ t, independent L (flat J) t * weightedGain f x y (drawWeight x y s t)) ≤
      (Fintype.card L:ℝ)^2 * (1-holes E I J) * gain f x y (flat E) := by
  have h (s : L → I) : (∑ t, independent L (flat J) t * weightedGain f x y (drawWeight x y s t)) ≤
      (Fintype.card L:ℝ)/Fintype.card J * weightedGain f x y (fun e => (tally s (x e):ℝ)) := by
    have hh := weighted_disclose hf.2.1 hf.2.2 y x (w:=fun e => (tally s (x e):ℝ))
      (fun _ => by positivity) (independent_law L (flat_law (E:=J))).1
      (k:=fun t j => (tally t j:ℝ)) (fun _ _ => by positivity)
      (by positivity : 0 < (Fintype.card L:ℝ)/Fintype.card J) (draw_tally L)
    unfold drawWeight
    simpa only [weighted_reverse,mul_comm] using hh
  have hh := weighted_disclose hf.1.1 hf.1.2 x y (w:=fun _ => 1)
    (fun _ => zero_le_one) (independent_law L (flat_law (E:=I))).1
    (k:=fun s i => (tally s i:ℝ)) (fun _ _ => by positivity)
    (by positivity : 0 < (Fintype.card L:ℝ)/Fintype.card I) (draw_tally L)
  simp only [mul_one,counting_gain] at hh
  apply (sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (h s)
    ((independent_law L (flat_law (E:=I))).1 s)).trans
  simp only [mul_left_comm (independent L (flat I) _) ((Fintype.card L:ℝ)/Fintype.card J),
    ← mul_sum]
  apply (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (Fintype.card L:ℝ)/Fintype.card J)).trans_eq
  rw [holes,sub_sub_cancel]
  field_simp

end ATG.Graphs
