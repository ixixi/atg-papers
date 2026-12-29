module

public import ATG.Graphs.Puncture

/-! Passing from sampled vertex lists to edge multiplicities. -/

@[expose] public section
noncomputable section
namespace ATG.Graphs

open ATG.A ATG.Types Filter Topology Real Finset
open scoped Classical

variable {L E I J : Type} [Fintype E] [Fintype I] [Fintype J]
  {x : E → I} {y : E → J} {w : E → ℝ} {f : Evaluation}

theorem total_marginal (x : E → I) (w : E → ℝ) :
    total (marginal x w) = total w := by
  simpa [total] using sum_marginal_mul x w (fun _ => 1)

theorem weighted_push (hf : Both f) (x : E → I) (y : E → J) (hw : ∀ a, 0 ≤ w a) :
    weightedGain f Prod.fst Prod.snd (marginal (pair x y) w) = weightedGain f x y w := by
  rw [weightedGain,total_marginal,weightedGain]
  rcases (total_nonneg hw).eq_or_lt with h|h
  · rw [← h,zero_mul,zero_mul]
  have he : normalized (marginal (pair x y) w) = marginal (pair x y) (normalized w) := by
    funext a
    rw [normalized,total_marginal,marginal_normalized]
  rw [he,gain_push hf.1.1 hf.1.2 _ _ _ (normalized_law hw h)]
  rfl

def cellMiss (x : E → I) (y : E → J) (i : I) (j : J) : ℝ :=
  if supportOf x y i j then 0 else 1

omit [Fintype I] [Fintype J] in
theorem support_push (hi : Function.Injective (pair x y)) (u : I → ℝ) (v : J → ℝ) (i : I) (j : J) :
    marginal (pair x y) (fun e => u (x e) * v (y e)) (i,j) =
      u i * v j * (1-cellMiss x y i j) := by
  by_cases h : supportOf x y i j
  · rw [cellMiss,ite_eq_left h]
    obtain ⟨e,rfl,rfl⟩ := h
    rw [show (x e,y e) = pair x y e from rfl]
    simp [marginal,hi.eq_iff]
  have hn (e : E) : pair x y e ≠ (i,j) :=
    fun he => h ⟨e,congrArg Prod.fst he,congrArg Prod.snd he⟩
  simp [cellMiss,h,marginal,hn]

variable [Fintype L] [DecidableEq L] {s : L → I} {t : L → J}

def singleMiss (x : E → I) (y : E → J) (s : L → I) (t : L → J) (a b : L) : Prop :=
  ∀ z : L × L, cellMiss x y (s z.1) (t z.2) = if z = (a,b) then 1 else 0

omit [Fintype I] [Fintype J] in
theorem single_push (hi : Function.Injective (pair x y)) {a b : L} (h : singleMiss x y s t a b) :
    marginal (pair x y) (drawWeight x y s t) =
      marginal (pair (s ∘ Prod.fst) (t ∘ Prod.snd)) (puncture a b) := by
  funext ⟨i,j⟩
  have ht := support_push hi (fun i => (tally s i:ℝ)) (fun j => (tally t j:ℝ)) i j
  change marginal (pair x y) (drawWeight x y s t) (i,j) = _ at ht
  rw [ht,tally_indicator,tally_indicator,sum_mul,sum_mul,marginal,Fintype.sum_prod_type]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_sum,sum_mul]
  refine sum_congr rfl fun l _ => ?_
  by_cases hk : s k = i
  · by_cases hl : t l = j
    · subst i j
      have he := h (k,l)
      simp only at he
      rw [he]
      by_cases hm : (k,l) = (a,b) <;> simp [pair,puncture,hm]
    simp [hl,pair]
  simp [hk,pair]

theorem single_price (hf : Both f) (hi : Function.Injective (pair x y))
    (hl : 1 < sideLength L) {a b : L} (h : singleMiss x y s t a b) :
    weightedGain f x y (drawWeight x y s t) = squareRate f L := by
  have hm := h (a,b)
  simp only [ite_true] at hm
  have hs (i : L) (he : s i = s a) : i = a := by
    have hh := h (i,b)
    simp [he,hm] at hh
    exact hh
  have ht (j : L) (he : t j = t b) : j = b := by
    have hh := h (a,j)
    simp [he,hm] at hh
    exact hh
  rw [← weighted_push hf x y (w:=drawWeight x y s t) (by intro e; unfold drawWeight; positivity),
    single_push hi h,weighted_push hf _ _ (fun _ => by unfold puncture; split <;> norm_num)]
  exact puncture_price hf hl a b s t hs ht

end ATG.Graphs
