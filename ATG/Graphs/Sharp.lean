module

public import ATG.Graphs.Regular

/-! The best information coefficient over all finite joint laws. -/

@[expose] public section
noncomputable section
namespace ATG.Graphs

open ATG.A ATG.Types Filter Topology Real Finset Equiv
open scoped Classical

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J] {p : A → ℝ} {f : Evaluation}

theorem empirical_sharp [DecidableEq A] [Nonempty A] (hf : Both f) (x : A → I) (y : A → J) :
    coefficient f * (entropy (empirical x) + entropy (empirical y) - entropy (empirical (pair x y))) ≤
      entropy (empirical x) + entropy (empirical y) - empiricalFee f x y := by
  have h := (extent_tendsto x).add (extent_tendsto y)
  apply le_of_tendsto_of_tendsto ((h.sub (extent_tendsto (pair x y))).const_mul (coefficient f))
    (h.sub (empiricalFee_tendsto hf.1.1 hf.1.2 x y))
  filter_upwards with n
  rw [← add_div,← sub_div,← sub_div,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (class_bound hf (copies x n) (copies y n)) (by positivity)

theorem information_bound (hf : Both f) (x : A → I) (y : A → J) (hp : p ∈ laws A) :
    coefficient f * information x y p ≤ deficit f x y p := by
  have h := (entropy_approx x hp).add (entropy_approx y hp)
  apply le_of_tendsto_of_tendsto ((h.sub (entropy_approx (pair x y) hp)).const_mul (coefficient f))
    (h.sub (approx_limit hf.1.1 hf.1.2 x y hp))
  have : Nonempty A := laws_nonempty hp
  filter_upwards with n
  have : Nonempty (Sample n p) := sample_nonempty _ _
  exact empirical_sharp hf (x ∘ (Sigma.fst : Sample n p → A)) (y ∘ Sigma.fst)

theorem gain_bound (hf : Both f) (x : A → I) (y : A → J) (hp : p ∈ laws A) :
    gain f x y p ≤ alpha f * information x y p := by
  have h := information_bound hf x y hp
  unfold coefficient at h
  rw [gain]
  linarith

def informationRatios (f : Evaluation) : Set ℝ :=
  {v | ∃ (D L R : Type) (_ : Fintype D) (_ : Fintype L) (_ : Fintype R)
    (l : D → L) (r : D → R) (q : D → ℝ), q ∈ laws D ∧ 0 < information l r q ∧
      v = gain f l r q / information l r q}

theorem sharp_constant (hf : Both f) : IsLUB (informationRatios f) (alpha f) := by
  constructor
  · rintro _ ⟨D,L,R,hd,hl,hr,l,r,q,hq,hi,rfl⟩
    exact (div_le_iff₀ hi).mpr (gain_bound hf l r hq)
  intro c hc
  apply best_lower hf
  intro a b ha hb hab hi
  exact hc ⟨Bool × Bool,Bool,Bool,inferInstance,inferInstance,inferInstance,
    Prod.fst,Prod.snd,three a b,three_law ha.le hb.le hab.le,hi,rfl⟩

theorem universal_coefficient :
    ∃ δ : ℝ, 0 < δ ∧ ∀ f : Evaluation, System f →
      δ < alpha (middle f) ∧ alpha (middle f) ≤ 1/2 ∧
      Tendsto (fun u => (1-2*u) * threeGain (middle f) u u / u^2) (𝓝[>] 0)
        (𝓝 (alpha (middle f))) ∧ IsLUB (informationRatios (middle f)) (alpha (middle f)) := by
  obtain ⟨δ,hδ,h⟩ := alpha_uniform_positive
  exact ⟨δ,hδ,fun f hf => ⟨h f hf,(alpha_bounds hf.2).2,balanced_limit hf.2,sharp_constant hf.2⟩⟩

end ATG.Graphs
