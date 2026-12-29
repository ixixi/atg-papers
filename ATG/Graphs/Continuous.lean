module

public import ATG.Graphs.Edit

/-! Continuous type prices of two observations on an arbitrary finite
law. The approximation puts positive weight even at unused letters. -/

@[expose] public section
noncomputable section
namespace ATG.Graphs

open ATG.A ATG.Types Filter Topology Real Finset Equiv
open scoped Classical

variable {D E I J A : Type} [Fintype D] [Fintype E] [Fintype I] [Fintype J] [Fintype A]
  {f : Evaluation} {p q : A → ℝ}

def approxPrice (f : Evaluation) (l : A → I) (r : A → J) (p : A → ℝ) (n : ℕ) : ℝ :=
  empiricalFee f (l ∘ (Sigma.fst : Sample n p → A)) (r ∘ Sigma.fst)

def typePrice (f : Evaluation) (l : A → I) (r : A → J) (p : A → ℝ) : ℝ :=
  limUnder atTop (approxPrice f l r p)

theorem laws_nonempty (hp : p ∈ laws A) : Nonempty A := by
  by_contra! h
  have ht := hp.2
  simp at ht

theorem limit_edit {T : Type*} {s : Filter T} {x y : T → A → ℝ}
    (hx : Tendsto x s (𝓝 p)) (hy : Tendsto y s (𝓝 q)) :
    Tendsto (fun t => editCost (x t) (y t)) s (𝓝 (editCost p q)) :=
  by
    let g := fun w : (A → ℝ) × (A → ℝ) => editCost w.1 w.2
    have hc : Continuous g := continuous_edit
    simpa only [Function.comp_def,g] using (hc.tendsto (p,q)).comp (hx.prodMk_nhds hy)

theorem approx_limit (hf : LocalRules f) (hm : Multiplicative f)
    (l : A → I) (r : A → J) (hp : p ∈ laws A) :
    Tendsto (approxPrice f l r p) atTop (𝓝 (typePrice f l r p)) := by
  have : Nonempty A := laws_nonempty hp
  apply CauchySeq.tendsto_limUnder
  rw [cauchySeq_iff_tendsto_dist_atTop_0,← prod_atTop_atTop_eq]
  have ht := sample_limit hp
  have h₁ := ht.comp (tendsto_fst (g:=(atTop : Filter ℕ)))
  have h₂ := ht.comp (tendsto_snd (f:=(atTop : Filter ℕ)))
  have hu := (limit_edit h₁ h₂).max (limit_edit h₂ h₁)
  rw [edit_zero hp,max_self] at hu
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ hu
  filter_upwards with u
  have h₁' : Nonempty (Sample u.1 p) := sample_nonempty _ _
  have h₂' : Nonempty (Sample u.2 p) := sample_nonempty _ _
  rw [Real.dist_eq,abs_le]
  constructor
  · exact neg_le_sub_iff_le_add.mpr (by
      exact (edit_bound hf hm l r _ _).trans (add_le_add le_rfl (le_max_left _ _)))
  exact sub_le_iff_le_add'.mpr
    ((edit_bound hf hm l r _ _).trans (add_le_add le_rfl (le_max_right _ _)))


theorem typePrice_edit (hf : LocalRules f) (hm : Multiplicative f)
    (l : A → I) (r : A → J) (hp : p ∈ laws A) (hq : q ∈ laws A) :
    typePrice f l r q ≤ typePrice f l r p + editCost p q := by
  have : Nonempty A := laws_nonempty hp
  apply le_of_tendsto_of_tendsto (approx_limit hf hm l r hq)
    ((approx_limit hf hm l r hp).add (limit_edit (sample_limit hp) (sample_limit hq)))
  filter_upwards with n
  have h₁ : Nonempty (Sample n p) := sample_nonempty _ _
  have h₂ : Nonempty (Sample n q) := sample_nonempty _ _
  exact edit_bound hf hm l r (Sigma.fst : Sample n p → A) (Sigma.fst : Sample n q → A)

theorem typePrice_continuous (hf : LocalRules f) (hm : Multiplicative f)
    (l : A → I) (r : A → J) : ContinuousOn (typePrice f l r) (laws A) := by
  intro p hp
  have hi : Tendsto id (𝓝[laws A] p) (𝓝 p) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hc := tendsto_const_nhds (x:=p) (f:=𝓝[laws A] p)
  have ht := (tendsto_const_nhds (x:=typePrice f l r p)).sub (limit_edit hi hc)
  have hu := (tendsto_const_nhds (x:=typePrice f l r p)).add (limit_edit hc hi)
  rw [edit_zero hp,sub_zero] at ht
  rw [edit_zero hp,add_zero] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' ht hu
  · filter_upwards [self_mem_nhdsWithin] with q hq
    exact sub_le_iff_le_add.mpr (typePrice_edit hf hm l r hq hp)
  filter_upwards [self_mem_nhdsWithin] with q hq
  exact typePrice_edit hf hm l r hp hq

theorem typePrice_empirical [DecidableEq D] [Nonempty D]
    (hf : LocalRules f) (hm : Multiplicative f) (l : A → I) (r : A → J) (x : D → A) :
    typePrice f l r (empirical x) = empiricalFee f (l ∘ x) (r ∘ x) := by
  have : Nonempty A := Nonempty.map x ‹Nonempty D›
  have hp := empirical_mem x
  have ht := approx_limit hf hm l r hp
  have hu := sample_limit hp
  have hc := tendsto_const_nhds (x:=empirical x) (f:=(atTop : Filter ℕ))
  have h₁ := limit_edit hu hc
  have h₂ := limit_edit hc hu
  rw [edit_zero hp] at h₁ h₂
  apply le_antisymm
  · have h := (tendsto_const_nhds (x:=empiricalFee f (l ∘ x) (r ∘ x))).add h₂
    rw [add_zero] at h
    apply le_of_tendsto_of_tendsto ht h
    filter_upwards with n
    have hn : Nonempty (Sample n (empirical x)) := sample_nonempty _ _
    exact edit_bound hf hm l r x (Sigma.fst : Sample n (empirical x) → A)
  have h := ht.add h₁
  rw [add_zero] at h
  apply ge_of_tendsto h
  filter_upwards with n
  have hn : Nonempty (Sample n (empirical x)) := sample_nonempty _ _
  exact edit_bound hf hm l r (Sigma.fst : Sample n (empirical x) → A) x


theorem typePrice_limit {T : Type*} {s : Filter T} {x : T → A → ℝ}
    (hf : LocalRules f) (hm : Multiplicative f) (l : A → I) (r : A → J)
    (hp : p ∈ laws A) (hx : Tendsto x s (𝓝 p)) (h : ∀ᶠ t in s, x t ∈ laws A) :
    Tendsto (fun t => typePrice f l r (x t)) s (𝓝 (typePrice f l r p)) :=
  (typePrice_continuous hf hm l r p hp).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hx,h⟩)

omit [Fintype I] in
theorem empirical_push (u : A → I) (x : D → A) :
    marginal u (empirical x) = empirical (u ∘ x) := by
  rw [empirical_marginal,empirical_marginal,push_twice]

theorem typePrice_push (hf : LocalRules f) (hm : Multiplicative f)
    (l : E → I) (r : E → J) (u : A → E) (hp : p ∈ laws A) :
    typePrice f l r (marginal u p) = typePrice f (l ∘ u) (r ∘ u) p := by
  have : Nonempty A := laws_nonempty hp
  have ht := (continuous_marginal u).continuousAt.tendsto.comp (sample_limit hp)
  have hu := typePrice_limit hf hm l r (marginal_mem u hp) ht (by
    filter_upwards with n
    have hn : Nonempty (Sample n p) := sample_nonempty _ _
    exact marginal_mem u (empirical_mem _))
  apply tendsto_nhds_unique hu
  apply (approx_limit hf hm (l ∘ u) (r ∘ u) hp).congr
  intro n
  have hn : Nonempty (Sample n p) := sample_nonempty _ _
  rw [Function.comp_apply,empirical_push,typePrice_empirical hf hm]
  rfl

theorem entropy_approx (l : A → I) (hp : p ∈ laws A) :
    Tendsto (fun n => entropy (empirical (l ∘ (Sigma.fst : Sample n p → A)))) atTop
      (𝓝 (entropy (marginal l p))) := by
  apply ((continuous_entropy.comp (continuous_marginal l)).continuousAt.tendsto.comp
    (sample_limit hp)).congr
  exact fun _ => congrArg entropy (empirical_push _ _)

end ATG.Graphs
