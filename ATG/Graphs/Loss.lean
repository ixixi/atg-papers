module

public import ATG.Graphs.Variance

/-! Finite estimates for the price loss relative to the complete graph. -/

@[expose] public section
noncomputable section
namespace ATG.Graphs

open ATG.A ATG.Types Filter Topology Real Finset
open scoped Classical

variable {E I J : Type} [Fintype E] [Fintype I] [Fintype J]
  {x : E → I} {y : E → J} {p : E → ℝ} {f : Evaluation}

def loss (f : Evaluation) (x : E → I) (y : E → J) :=
  log (Fintype.card I * (Fintype.card J:ℝ)) - fee f x y

def penalty (f : Evaluation) (x : E → I) (y : E → J) (p : E → ℝ) :=
  (1-coefficient f) * (relative (marginal x p) + relative (marginal y p)) +
    coefficient f * relative p

theorem relative_continuous (E : Type) [Fintype E] : Continuous (relative (A:=E)) :=
  continuous_const.sub continuous_entropy

theorem penalty_continuous (f : Evaluation) (x : E → I) (y : E → J) :
    Continuous (penalty f x y) :=
  (continuous_const.mul (((relative_continuous I).comp (continuous_marginal x)).add
    ((relative_continuous J).comp (continuous_marginal y)))).add
      (continuous_const.mul (relative_continuous E))

variable [Nonempty E] [Nonempty I] [Nonempty J]

theorem log_density (E I J : Type) [Fintype E] [Fintype I] [Fintype J]
    [Nonempty E] [Nonempty I] [Nonempty J] :
    log (1-holes E I J) = log (Fintype.card E) - (log (Fintype.card I) + log (Fintype.card J)) := by
  rw [holes,sub_sub_cancel,log_div (by positivity) (by positivity),log_mul (by positivity)
    (by positivity)]

theorem loss_at_max (hf : Both f) (hi : Function.Injective (pair x y)) (hp : p ∈ laws E)
    (hm : typePrice f x y p = fee f x y) :
    coefficient f * (-log (1-holes E I J)) + penalty f x y p ≤ loss f x y := by
  have h := information_bound hf x y hp
  rw [deficit,hm,information,entropy_injection _ _ hi] at h
  rw [penalty,loss,log_density,log_mul (by positivity) (by positivity)]
  unfold relative
  linarith only [h]

theorem loss_minimum (hf : Both f) (hi : Function.Injective (pair x y)) :
    ∃ p ∈ laws E, IsMinOn (penalty f x y) (laws E) p ∧
      coefficient f * (-log (1-holes E I J)) + penalty f x y p ≤ loss f x y := by
  obtain ⟨p,hp,hm⟩ := compact_laws.exists_isMinOn nonempty_laws
    (penalty_continuous f x y).continuousOn
  obtain ⟨q,hq,_,he⟩ := price_maximum hf.1.1 hf.1.2 x y
  exact ⟨p,hp,hm,(add_le_add_right (hm hq) _).trans (loss_at_max hf hi hq he)⟩

theorem penalty_variance (hf : Both f) (hi : Function.Injective (pair x y)) (hp : p ∈ laws E) :
    coefficient f / 16 * (meanSquare J x + meanSquare I y - 2*(holes E I J)^2) ≤
      penalty f x y p := by
  have h := variance_cost (swapped_simple hi) hp
  rw [← holes_comm E I J] at h
  have hc := coefficient_bounds hf
  have hm : 0 ≤ 1 - coefficient f - coefficient f / 2 := by linarith [hc.2]
  rw [penalty]
  linarith only [mul_le_mul_of_nonneg_left (add_le_add (variance_cost hi hp) h) hc.1,
    mul_nonneg hm (add_nonneg (relative_nonneg (marginal_mem x hp))
      (relative_nonneg (marginal_mem y hp)))]

theorem loss_variance (hf : Both f) (hi : Function.Injective (pair x y)) (h : 0 < holes E I J) :
    coefficient f * (-log (1-holes E I J)) +
      coefficient f / 16 * (holes E I J * scatter x y - 2*(holes E I J)^2) ≤ loss f x y := by
  obtain ⟨p,hp,_,hm⟩ := loss_minimum hf hi
  rw [scatter_identity h]
  exact (add_le_add_right (penalty_variance hf hi hp) _).trans hm

theorem loss_uniform (hf : Both f) (hi : Function.Injective (pair x y)) (h : 0 < holes E I J) :
    loss f x y ≤ -log (1-holes E I J)/2 + holes E I J * scatter x y / (2*(1-holes E I J)^2) -
      gain f x y (flat E) := by
  have hs := row_chi I y
  rw [← holes_comm E I J] at hs
  have hw : relative (marginal x (flat E)) + relative (marginal y (flat E)) ≤
      (meanSquare J x + meanSquare I y) / (1-holes E I J)^2 := by
    rw [le_div_iff₀ (sq_pos_of_pos (sub_pos.mpr (holes_lt E I J)))]
    linarith only [hs,row_chi J x,sq_nonneg (holes E I J)]
  rw [loss,log_mul (by positivity) (by positivity),log_density,scatter_identity h,
    gain_score _ _ _ hi,score,flat_entropy]
  rw [div_mul_eq_div_div_swap]
  unfold relative at hw
  linarith only [hw,typePrice_le_fee hf.1.1 hf.1.2 x y (flat_law (E:=E))]

end ATG.Graphs
