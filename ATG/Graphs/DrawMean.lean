module

public import ATG.Graphs.Single

/-! First and second moments of missing positions in a sampled square. -/

@[expose] public section
noncomputable section
namespace ATG.Graphs

open ATG.A ATG.Types Filter Topology Real Finset
open scoped Classical

variable {L E I J : Type} [Fintype E] [Fintype I] [Fintype J] {x : E → I} {y : E → J}

omit [Fintype E] [Fintype I] [Fintype J] in
theorem cellMiss_flip (x : E → I) (y : E → J) (i : I) (j : J) :
    cellMiss x y i j = cellMiss y x j i := by
  have he : supportOf x y i j ↔ supportOf y x j i := by simp [supportOf,and_comm]
  by_cases h : supportOf x y i j
  · simp [cellMiss,h,he.mp h]
  simp [cellMiss,h,mt he.mpr h]

omit [Fintype E] [Fintype I] [Fintype J] in
theorem cellMiss_binary (x : E → I) (y : E → J) (i : I) (j : J) :
    cellMiss x y i j = 0 ∨ cellMiss x y i j = 1 := by unfold cellMiss; split <;> simp

variable [Nonempty E] [Nonempty I] [Nonempty J]

omit [Nonempty E] [Nonempty I] in
theorem miss_mean (hi : Function.Injective (pair x y)) (i : I) :
    ∑ j, flat J j * cellMiss x y i j = rowMiss J x i := by
  have he : ∑ j, (1 - cellMiss x y i j) = tally x i := by
    have h := row_pair_sum x y (fun _ => 1) i
    have hm (j : J) := support_push hi (fun _ => 1) (fun _ => 1) i j
    simp only [one_mul] at hm
    simp only [hm] at h
    rw [h,marginal,tally_indicator]
  rw [sum_sub_distrib] at he
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one] at he
  have hn : 0 < (Fintype.card J:ℝ) := by positivity
  simp only [flat,← mul_sum,rowMiss]
  field_simp
  linarith

variable [Fintype L] [DecidableEq L]

def drawMean (g : (L → I) → (L → J) → ℝ) :=
  ∑ s, independent L (flat I) s * ∑ t, independent L (flat J) t * g s t

omit [Nonempty I] [Nonempty J] in
theorem drawMean_flip (g : (L → I) → (L → J) → ℝ) :
    drawMean g = drawMean (fun t s => g s t) := by
  simp only [drawMean,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun s _ => sum_congr rfl fun t _ => mul_left_comm _ _ _

omit [Nonempty I] [Nonempty J] in
theorem drawMean_sum {D : Type} [Fintype D] (g : D → (L → I) → (L → J) → ℝ) :
    drawMean (fun s t => ∑ i, g i s t) = ∑ i, drawMean (g i) := by
  simp only [drawMean,mul_sum]
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun i (s : L → I) =>
    ∑ t, independent L (flat I) s * (independent L (flat J) t * g i s t))]
  exact sum_congr rfl fun _ _ => sum_comm

omit [Nonempty I] [Nonempty J] in
theorem drawMean_sub (g k : (L → I) → (L → J) → ℝ) :
    drawMean (fun s t => g s t - k s t) = drawMean g - drawMean k := by
  simp [drawMean,mul_sub,sum_sub_distrib]

omit [Nonempty I] [Nonempty J] in
theorem drawMean_mul (c : ℝ) (g : (L → I) → (L → J) → ℝ) :
    drawMean (fun s t => c * g s t) = c * drawMean g := by
  simp only [drawMean,mul_left_comm _ c,← mul_sum]

theorem drawMean_le {g k : (L → I) → (L → J) → ℝ} (h : ∀ s t, g s t ≤ k s t) :
    drawMean g ≤ drawMean k :=
  sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
    (sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (h s t)
      ((independent_law L (flat_law (E:=J))).1 _)) ((independent_law L (flat_law (E:=I))).1 _)

def hit (x : E → I) (y : E → J) (z : L × L) (s : L → I) (t : L → J) :=
  cellMiss x y (s z.1) (t z.2)

theorem hit_mean (hi : Function.Injective (pair x y)) (z : L × L) :
    drawMean (hit x y z) = holes E I J := by
  have he (s : L → I) := independent_term L (flat_law (E:=J)) z.2 (cellMiss x y (s z.1))
  simp only [drawMean,hit,he,miss_mean hi]
  rw [independent_term L (flat_law (E:=I)) z.1 (rowMiss J x),row_average]


theorem hit_two_cols (hi : Function.Injective (pair x y)) (a b c d : L) (h : b ≠ d) :
    drawMean (fun s t => hit x y (a,b) s t * hit x y (c,d) s t) ≤ meanSquare J x := by
  have he (s : L → I) := independent_two (flat_law (E:=J)) h
    (cellMiss x y (s a)) (cellMiss x y (s c))
  simp only [drawMean,hit,he,miss_mean hi]
  by_cases ha : a=c
  · subst c
    simpa only [meanSquare,← pow_two] using (independent_term L (flat_law (E:=I)) a
      (fun i => (rowMiss J x i)^2)).le
  rw [independent_two (flat_law (E:=I)) ha (rowMiss J x) (rowMiss J x),row_average,← pow_two]
  exact variance_nonneg J x

theorem hit_two (hi : Function.Injective (pair x y)) (h : 0 < holes E I J)
    (z w : L × L) (he : z ≠ w) :
    drawMean (fun s t => hit x y z s t * hit x y w s t) ≤ holes E I J * scatter x y := by
  obtain ⟨a,b⟩ := z
  obtain ⟨c,d⟩ := w
  rw [scatter_identity h]
  by_cases hd : b=d
  · have ha : a ≠ c := fun h' => he (Prod.ext h' hd)
    rw [drawMean_flip]
    simp only [hit,cellMiss_flip x y]
    exact (hit_two_cols (swapped_simple hi) b a d c ha).trans
      (le_add_of_nonneg_left ((sq_nonneg _).trans (variance_nonneg J x)))
  exact (hit_two_cols hi a b c d hd).trans
    (le_add_of_nonneg_right ((sq_nonneg _).trans (variance_nonneg I y)))


end ATG.Graphs
