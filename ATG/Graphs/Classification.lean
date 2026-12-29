module

public import ATG.Graphs.BlockMass

/-! Equality and a price-independent strict bound for finite simple
bipartite graphs. -/

@[expose] public section
noncomputable section
namespace ATG.Graphs

open ATG.A ATG.Types ATG.B Finset Real
open scoped Classical

variable {E I J : Type} [Fintype E] {x : E → I} {y : E → J}

theorem marginal_div (x : E → I) (w : E → ℝ) (s : ℝ) (i : I) :
    marginal x (fun e => w e / s) i = marginal x w i / s := by
  simp [marginal,sum_div,ite_div]

variable [Fintype I] [Fintype J] [Nonempty E] {f : Evaluation}

theorem biclique_exact (hi : Function.Injective (pair x y)) (h : Bicliques x y) :
    ∃ p ∈ laws E, IsMaxOn (score x y) (laws E) p ∧
      score x y p = 3/2 * log (∑ e, blockMass x y e) ∧
      ∀ f : Evaluation, Both f → fee f x y = score x y p := by
  let s := ∑ e, blockMass x y e
  let p := fun e => blockMass x y e / s
  have hs : 0 < s := sum_pos (fun e _ => blockMass_pos x y e) univ_nonempty
  have hp : p ∈ laws E := by
    refine ⟨fun e => div_nonneg (blockMass_pos x y e).le hs.le,?_⟩
    exact (sum_div _ _ _).symm.trans (div_self hs.ne')
  have ht : 0 < (s^3)⁻¹ := by positivity
  have hw (e : E) : weight x y p e = (s^3)⁻¹ := by
    unfold p
    rw [weight,marginal_div,marginal_div,div_mul_div_comm,div_mul_div_comm]
    rw [show s * s * s = s^3 by ring,← weight,block_weight hi h e,one_div]
  have he := (certify x y hp ht hw).1
  rw [log_inv,log_pow] at he
  have hval : score x y p = 3/2 * log s := by norm_num at he; linarith
  refine ⟨p,hp,(max_score_iff x y hp).mpr ⟨_,ht,hw⟩,hval,?_⟩
  intro f hf
  apply le_antisymm _ (score_le_fee hf hi hp)
  rw [hval,fee]
  exact mul_le_mul_of_nonneg_left
    (log_le_log (edges_pos hf.1.1 hf.1.2 _ _) (block_bound hf hi h)) (by norm_num)

/-- Every connected component containing an edge is complete bipartite
exactly when there is no induced three-edge path. Otherwise a single
positive gap works for every whole-plane extension. -/
theorem graph_classification (hi : Function.Injective (pair x y)) :
    ∃ p ∈ laws E, IsMaxOn (score x y) (laws E) p ∧
      (∀ f : Evaluation, System f →
        score x y p ≤ fee (middle f) x y ∧
        (fee (middle f) x y = score x y p ↔ Bicliques x y)) ∧
      (¬ Bicliques x y → ∃ ε : ℝ, 0 < ε ∧ ∀ f : Evaluation, System f →
        ∀ q ∈ laws E, score x y q + ε < fee (middle f) x y) := by
  by_cases h : Bicliques x y
  · obtain ⟨p,hp,hm,_,he⟩ := biclique_exact hi h
    exact ⟨p,hp,hm,fun f hf => ⟨(he _ hf.2).ge,iff_of_true (he _ hf.2) h⟩,fun hn => (hn h).elim⟩
  have hh := mt no_path_iff.mpr h
  push Not at hh
  obtain ⟨z,a,b,ht⟩ := hh
  obtain ⟨p,hp,hm⟩ := exists_max_score x y
  obtain ⟨ε,hε,hg⟩ := strict_graph ht hi
  refine ⟨p,hp,hm,?_,fun _ => ⟨ε,hε,hg⟩⟩
  intro f hf
  have hs := hg f hf p hp
  exact ⟨by linarith,iff_of_false (by linarith) h⟩

end ATG.Graphs
