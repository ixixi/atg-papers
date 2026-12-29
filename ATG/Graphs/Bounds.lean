module

public import ATG.Graphs.RealMatching

/-! Both entropy bounds for the continuous type price. -/

@[expose] public section
noncomputable section
namespace ATG.Graphs

open ATG.A ATG.Types Filter Topology Real Finset Equiv
open scoped Classical

variable {A D I J K L : Type} [Fintype A] [Fintype D] [Fintype I] [Fintype J]
  [Fintype K] [Fintype L] {f : Evaluation} {p : A → ℝ}

theorem empirical_capacity [DecidableEq D] [Nonempty D] (hf : Both f) (x : D → I) (y : D → J) :
    empiricalFee f x y ≤ entropy (empirical x) + entropy (empirical y) := by
  apply le_of_tendsto_of_tendsto (empiricalFee_tendsto hf.1.1 hf.1.2 x y)
    ((extent_tendsto x).add (extent_tendsto y))
  filter_upwards with n
  rw [← add_div]
  exact div_le_div_of_nonneg_right (capacity hf _ _) (by positivity)

theorem gain_formula (f : Evaluation) (l : A → I) (r : A → J) (p : A → ℝ) :
    gain f l r p = typePrice f l r p -
      (entropy (marginal l p) + entropy (marginal r p) + entropy (marginal (pair l r) p)) / 2 := by
  unfold gain deficit information
  ring

theorem gain_empirical [DecidableEq D] [Nonempty D] (hf : LocalRules f)
    (hm : Multiplicative f) (l : A → I) (r : A → J) (x : D → A) :
    gain f l r (empirical x) = premium f (l ∘ x) (r ∘ x) := by
  rw [gain_formula,typePrice_empirical hf hm,empirical_push,empirical_push,empirical_push]
  rfl

theorem gain_flat [DecidableEq A] [Nonempty A] (hf : LocalRules f) (hm : Multiplicative f)
    (l : A → I) (r : A → J) : gain f l r (flat A) = premium f l r := by
  have h : empirical (id : A → A) = flat A := by
    rw [empirical_marginal]
    funext a
    rw [marginal,sum_eq_single a]
    · simp
    · intro i _ hi
      simp [hi]
    · simp
  rw [← h,gain_empirical hf hm]
  rfl

theorem deficit_nonneg (hf : Both f) (l : A → I) (r : A → J) (hp : p ∈ laws A) :
    0 ≤ deficit f l r p := by
  have : Nonempty A := laws_nonempty hp
  apply sub_nonneg.mpr
  apply le_of_tendsto_of_tendsto (approx_limit hf.1.1 hf.1.2 l r hp)
    ((entropy_approx l hp).add (entropy_approx r hp))
  filter_upwards with n
  have : Nonempty (Sample n p) := sample_nonempty _ _
  exact empirical_capacity hf _ _

theorem gain_nonneg (hf : Both f) (l : A → I) (r : A → J) (hp : p ∈ laws A) :
    0 ≤ gain f l r p := by
  have : Nonempty A := laws_nonempty hp
  rw [gain_formula]
  apply sub_nonneg.mpr
  apply le_of_tendsto_of_tendsto (((entropy_approx l hp).add (entropy_approx r hp) |>.add
    (entropy_approx (pair l r) hp)).div_const 2) (approx_limit hf.1.1 hf.1.2 l r hp)
  filter_upwards with n
  have : Nonempty (Sample n p) := sample_nonempty _ _
  exact empirical_dominance hf _ _

theorem gain_le (hf : Both f) (l : A → I) (r : A → J) (hp : p ∈ laws A) :
    gain f l r p ≤ information l r p / 2 :=
  sub_le_self _ (deficit_nonneg hf l r hp)

theorem gain_zero (hf : Both f) (l : A → I) (r : A → J)
    (hp : p ∈ laws A) (hi : information l r p = 0) : gain f l r p = 0 :=
  le_antisymm ((gain_le hf l r hp).trans (by rw [hi,zero_div])) (gain_nonneg hf l r hp)

end ATG.Graphs
