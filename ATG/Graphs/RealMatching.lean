module

public import ATG.Graphs.Continuous

/-! The common-coordinate inequality for arbitrary real probabilities.
The two orientations refer to the same evaluation on the ordered graph. -/

@[expose] public section
noncomputable section
namespace ATG.Graphs

open ATG.A ATG.Types Filter Topology Real Finset Equiv
open scoped Classical

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J] {f : Evaluation} {p : A → ℝ}

def information (l : A → I) (r : A → J) (p : A → ℝ) : ℝ :=
  entropy (marginal l p) + entropy (marginal r p) - entropy (marginal (pair l r) p)

def deficit (f : Evaluation) (l : A → I) (r : A → J) (p : A → ℝ) : ℝ :=
  entropy (marginal l p) + entropy (marginal r p) - typePrice f l r p

def gain (f : Evaluation) (l : A → I) (r : A → J) (p : A → ℝ) : ℝ :=
  information l r p / 2 - deficit f l r p

theorem typePrice_reverse (f : Evaluation) (l : A → I) (r : A → J) (p : A → ℝ) :
    typePrice (reverseSites f) r l p = typePrice f l r p := by
  unfold typePrice
  apply congrArg (limUnder atTop)
  funext n
  simp only [approxPrice,empiricalFee,batch,classFee,fee_reverse]

theorem continuous_information (l : A → I) (r : A → J) :
    Continuous (information l r) :=
  ((continuous_entropy.comp (continuous_marginal l)).add
    (continuous_entropy.comp (continuous_marginal r))).sub
    (continuous_entropy.comp (continuous_marginal (pair l r)))

theorem continuous_deficit (hf : LocalRules f) (hm : Multiplicative f)
    (l : A → I) (r : A → J) : ContinuousOn (deficit f l r) (laws A) :=
  ((continuous_entropy.comp (continuous_marginal l)).add
    (continuous_entropy.comp (continuous_marginal r))).continuousOn.sub
    (typePrice_continuous hf hm l r)

theorem continuous_gain (hf : LocalRules f) (hm : Multiplicative f)
    (l : A → I) (r : A → J) : ContinuousOn (gain f l r) (laws A) :=
  ((continuous_information l r).div_const 2).continuousOn.sub (continuous_deficit hf hm l r)

variable {T : Type} {Y : T → Type} [Fintype T] [Nonempty T] [∀ i, Fintype (Y i)]

theorem type_match (hf : LocalRules f) (hm : Multiplicative f)
    (z : A → I) (x : ∀ i, A → Y i) (hp : p ∈ laws A) :
    typePrice f z (fun a i => x i a) p ≤
      (∑ i, typePrice f z (x i) p) -
      (Fintype.card T - (1:ℝ)) * entropy (marginal z p) -
      ((∑ i, entropy (marginal (x i) p)) - entropy (marginal (fun a i => x i a) p)) / 2 := by
  have : Nonempty A := laws_nonempty hp
  have h₁ := tendsto_finsetSum univ fun i _ => approx_limit hf hm z (x i) hp
  have h₂ := tendsto_finsetSum univ fun i _ => entropy_approx (x i) hp
  apply le_of_tendsto_of_tendsto (approx_limit hf hm z (fun a i => x i a) hp)
    ((h₁.sub ((entropy_approx z hp).const_mul (Fintype.card T - (1:ℝ)))).sub
      ((h₂.sub (entropy_approx (fun a i => x i a) hp)).div_const 2))
  filter_upwards with n
  have : Nonempty (Sample n p) := sample_nonempty _ _
  exact empirical_match hf hm (z ∘ (Sigma.fst : Sample n p → A)) (fun i => x i ∘ Sigma.fst)

theorem type_match_right (hf : Both f) (x : ∀ i, A → Y i) (z : A → I) (hp : p ∈ laws A) :
    typePrice f (fun a i => x i a) z p ≤
      (∑ i, typePrice f (x i) z p) -
      (Fintype.card T - (1:ℝ)) * entropy (marginal z p) -
      ((∑ i, entropy (marginal (x i) p)) - entropy (marginal (fun a i => x i a) p)) / 2 := by
  simpa only [typePrice_reverse] using type_match hf.2.1 hf.2.2 z x hp

theorem deficit_match (hf : Both f) (x : ∀ i, A → Y i) (z : A → I) (hp : p ∈ laws A) :
    (∑ i, deficit f (x i) z p) -
      ((∑ i, entropy (marginal (x i) p)) - entropy (marginal (fun a i => x i a) p)) / 2 ≤
      deficit f (fun a i => x i a) z p := by
  simp only [deficit,sum_sub_distrib,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]
  linarith only [type_match_right hf x z hp]

end ATG.Graphs
