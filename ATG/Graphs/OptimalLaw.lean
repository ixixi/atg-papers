module

public import ATG.Graphs.Individual

/-! The explicit component sum, the normalized maximizing law, and its value. -/

@[expose] public section
noncomputable section
namespace ATG.Graphs

open ATG.A ATG.Types Filter Topology Real Finset Equiv
open scoped Classical

open ATG.B
attribute [local instance] componentFinite

variable {E I J : Type} [Fintype E] {x : E → I} {y : E → J}

def componentTotal (x : E → I) (y : E → J) :=
  ∑ c : Component x y, (tally (component x y) c : ℝ) ^ (2/3:ℝ)

theorem component_sum (x : E → I) (y : E → J) :
    (∑ e, blockMass x y e) = componentTotal x y := by
  rw [componentTotal,← Fintype.sum_fiberwise (component x y)]
  apply sum_congr rfl
  intro c _
  let A := {e // component x y e = c}
  have : Nonempty A := component_inhabited _
  have hp : (0:ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  have he (e : A) : blockMass x y e.val = (Fintype.card A:ℝ)^(-(1/3:ℝ)) := by
    rw [blockMass,e.property,tally_card]
  rw [sum_congr rfl (fun e _ => he e),sum_const,card_univ,nsmul_eq_mul,tally_card,
    show (2/3:ℝ) = 1 + -(1/3:ℝ) by norm_num, rpow_add hp,rpow_one]

variable [Fintype I] [Fintype J] [Nonempty E]

theorem optimal_law (hi : Function.Injective (pair x y)) (h : Bicliques x y) :
    let s := componentTotal x y
    let p := fun e => blockMass x y e / s
    p ∈ laws E ∧ IsMaxOn (score x y) (laws E) p ∧
      score x y p = 3/2 * log s ∧
      ∀ f : Evaluation, Both f → fee f x y = 3/2 * log s := by
  intro s p
  have he : s = ∑ e, blockMass x y e := (component_sum x y).symm
  have hs : 0 < s := he.symm ▸ sum_pos (fun e _ => blockMass_pos x y e) univ_nonempty
  have hp : p ∈ laws E := by
    refine ⟨fun e => div_nonneg (blockMass_pos x y e).le hs.le,?_⟩
    exact (sum_div _ _ _).symm.trans (by rw [← he,div_self hs.ne'])
  have ht : 0 < (s^3)⁻¹ := by positivity
  have hw (e : E) : weight x y p e = (s^3)⁻¹ := by
    unfold p
    rw [weight,marginal_div,marginal_div,div_mul_div_comm,div_mul_div_comm]
    rw [show s * s * s = s^3 by ring,← weight,block_weight hi h e,one_div]
  have hh := (certify x y hp ht hw).1
  rw [log_inv,log_pow] at hh
  have hval : score x y p = 3/2 * log s := by norm_num at hh; linarith
  refine ⟨hp,(max_score_iff x y hp).mpr ⟨_,ht,hw⟩,hval,?_⟩
  obtain ⟨q,_,_,hq,hf⟩ := biclique_exact hi h
  exact fun f h => (hf f h).trans (hq.trans (by rw [← he]))

end ATG.Graphs
