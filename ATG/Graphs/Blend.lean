module

public import ATG.Graphs.Coarse

/-! Extending inequalities on concatenated samples to concavity on
the full probability simplex. -/

@[expose] public section
noncomputable section
namespace ATG.Graphs

open ATG.A ATG.Types Filter Topology Real Finset Equiv
open scoped Classical

variable {A D E I J : Type} [Fintype A] [Fintype D] [Fintype E] [Fintype I] [Fintype J]
  {f : Evaluation} {p q : A → ℝ} {a b : ℝ}

theorem convex_laws (A : Type) [Fintype A] : Convex ℝ (laws A) := by
  intro p hp q hq a b ha hb hab
  refine ⟨fun i => add_nonneg (mul_nonneg ha (hp.1 i)) (mul_nonneg hb (hq.1 i)),?_⟩
  simpa only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,sum_add_distrib,← mul_sum,
    hp.2,hq.2,mul_one] using hab

omit [Fintype A] in
theorem empirical_merge [Nonempty D] [Nonempty E] (x : D → A) (y : E → A) :
    empirical (Sum.elim x y) =
    (Fintype.card D / (Fintype.card (D ⊕ E) : ℝ)) • empirical x +
    (Fintype.card E / (Fintype.card (D ⊕ E) : ℝ)) • empirical y := by
  have hd : (0:ℝ) < Fintype.card D := by exact_mod_cast Fintype.card_pos
  have he : (0:ℝ) < Fintype.card E := by exact_mod_cast Fintype.card_pos
  have ht : (0:ℝ) < Fintype.card (D ⊕ E) := by exact_mod_cast Fintype.card_pos
  funext i
  simp only [empirical,tally_concat,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Nat.cast_add]
  field_simp

def Concatenates (φ : (A → ℝ) → ℝ) : Prop :=
  ∀ {D E : Type} [Fintype D] [Fintype E] [Nonempty D] [Nonempty E] (x : D → A) (y : E → A),
    Fintype.card D * φ (empirical x) + Fintype.card E * φ (empirical y) ≤
      Fintype.card (D ⊕ E) * φ (empirical (Sum.elim x y))

variable {φ : (A → ℝ) → ℝ}

omit [Fintype A] in
theorem blend_empirical [Nonempty D] [Nonempty E] (h : Concatenates φ) (x : D → A)
    (y : E → A) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    (m / ((m:ℝ)+n)) * φ (empirical x) + (n / ((m:ℝ)+n)) * φ (empirical y) ≤
    φ ((m / ((m:ℝ)+n)) • empirical x + (n / ((m:ℝ)+n)) • empirical y) := by
  let d := m * Fintype.card E
  let e := n * Fintype.card D
  have hd : 0 < d := Nat.mul_pos hm Fintype.card_pos
  have he : 0 < e := Nat.mul_pos hn Fintype.card_pos
  have : NeZero d := ⟨hd.ne'⟩
  have : NeZero e := ⟨he.ne'⟩
  have hh := h (copies x d) (copies y e)
  rw [empirical_merge,empirical_copies x hd,empirical_copies y he] at hh
  have hp : (0:ℝ) < Fintype.card D := by exact_mod_cast Fintype.card_pos
  have hq : (0:ℝ) < Fintype.card E := by exact_mod_cast Fintype.card_pos
  have ht : (0:ℝ) < Fintype.card (Fin d × D ⊕ Fin e × E) := by exact_mod_cast Fintype.card_pos
  rw [← div_le_iff₀' ht,add_div,mul_div_right_comm,mul_div_right_comm _ (φ (empirical y))] at hh
  simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,d,e,Nat.cast_add,Nat.cast_mul] at hh
  have h₁ : (m:ℝ) * Fintype.card E * Fintype.card D /
      (m * Fintype.card E * Fintype.card D + n * Fintype.card D * Fintype.card E) = m / ((m:ℝ)+n) := by
    field_simp
  have h₂ : (n:ℝ) * Fintype.card D * Fintype.card E /
      (m * Fintype.card E * Fintype.card D + n * Fintype.card D * Fintype.card E) = n / ((m:ℝ)+n) := by
    field_simp
  rwa [h₁,h₂] at hh


theorem ratio_limit (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b = 1) :
    Tendsto (fun n => (samples n a:ℝ) / (samples n a + (samples n b:ℝ))) atTop (𝓝 a) := by
  have h₁ := samples_tendsto ha
  have h₂ := samples_tendsto hb
  have h := h₁.div (h₁.add h₂) (by rw [hab]; exact one_ne_zero)
  rw [hab,div_one] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  rw [Pi.div_apply,← add_div,div_div_div_cancel_right₀ (by positivity)]

theorem concat_concave (h : Concatenates φ) (hc : ContinuousOn φ (laws A)) :
    ConcaveOn ℝ (laws A) φ := by
  refine ⟨convex_laws A,?_⟩
  intro p hp q hq a b ha hb hab
  have : Nonempty A := laws_nonempty hp
  let x := fun n => (Sigma.fst : Sample n p → A)
  let y := fun n => (Sigma.fst : Sample n q → A)
  have hx (n : ℕ) : empirical (x n) ∈ laws A := by
    have : Nonempty (Sample n p) := sample_nonempty _ _
    exact empirical_mem _
  have hy (n : ℕ) : empirical (y n) ∈ laws A := by
    have : Nonempty (Sample n q) := sample_nonempty _ _
    exact empirical_mem _
  have h₁ := sample_limit hp
  have h₂ := sample_limit hq
  have h₃ := (hc p hp).tendsto.comp (tendsto_nhdsWithin_iff.mpr
    ⟨h₁,Eventually.of_forall hx⟩)
  have h₄ := (hc q hq).tendsto.comp (tendsto_nhdsWithin_iff.mpr
    ⟨h₂,Eventually.of_forall hy⟩)
  have ht := ratio_limit ha hb hab
  have hu := ratio_limit hb ha ((add_comm b a).trans hab)
  simp only [add_comm (samples _ b:ℝ)] at hu
  have hv := (ht.smul h₁).add (hu.smul h₂)
  have hw := (hc _ (convex_laws A hp hq ha hb hab)).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hv,by
      filter_upwards with n
      apply convex_laws A (hx n) (hy n) (by positivity) (by positivity)
      rw [← add_div,div_self (by unfold samples; positivity)]⟩)
  apply le_of_tendsto_of_tendsto ((ht.smul h₃).add (hu.smul h₄)) hw
  filter_upwards with n
  have h₅ : Nonempty (Sample n p) := sample_nonempty _ _
  have h₆ : Nonempty (Sample n q) := sample_nonempty _ _
  exact blend_empirical h (x n) (y n) (Nat.succ_pos _) (Nat.succ_pos _)


theorem batch_undivided [DecidableEq D] [Nonempty D] (hf : LocalRules f)
    (hm : Multiplicative f) (x : D → I) (y : D → J) :
    Tendsto (fun n => batch f x y n / (n:ℝ)) atTop
      (𝓝 (Fintype.card D * empiricalFee f x y)) := by
  have hd : (0:ℝ) < Fintype.card D := by exact_mod_cast Fintype.card_pos
  apply ((empiricalFee_tendsto hf hm x y).const_mul (Fintype.card D:ℝ)).congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  field_simp

theorem empirical_concat [DecidableEq D] [DecidableEq E] [Nonempty D] [Nonempty E]
    (hf : LocalRules f) (hm : Multiplicative f)
    (x : D → I) (y : D → J) (u : E → I) (v : E → J) :
    Fintype.card D * empiricalFee f x y + Fintype.card E * empiricalFee f u v ≤
      Fintype.card (D ⊕ E) * empiricalFee f (Sum.elim x u) (Sum.elim y v) := by
  apply le_of_tendsto_of_tendsto ((batch_undivided hf hm x y).add (batch_undivided hf hm u v))
    (batch_undivided hf hm (Sum.elim x u) (Sum.elim y v))
  filter_upwards with n
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply (classFee_concat hf hm _ _ _ _).trans
  let e := (prodSumDistrib (Fin n) D E).symm
  exact (classFee_reindex hf hm e (by rintro (d|d) <;> rfl)
    (by rintro (d|d) <;> rfl)).le

def corrected (f : Evaluation) (l : A → I) (r : A → J) (p : A → ℝ) : ℝ :=
  typePrice f l r p - entropy (marginal l p) - entropy (marginal r p) / 2

theorem corrected_empirical [DecidableEq D] [Nonempty D] (hf : LocalRules f)
    (hm : Multiplicative f) (l : A → I) (r : A → J) (x : D → A) :
    corrected f l r (empirical x) = adjusted f (l ∘ x) (r ∘ x) := by
  rw [corrected,typePrice_empirical hf hm,empirical_push,empirical_push]
  rfl

omit [Fintype A] [Fintype D] [Fintype E] [Fintype I] in
theorem comp_elim (l : A → I) (x : D → A) (y : E → A) :
    l ∘ Sum.elim x y = Sum.elim (l ∘ x) (l ∘ y) := by
  funext d
  cases d <;> rfl

theorem typePrice_concave (hf : LocalRules f) (hm : Multiplicative f)
    (l : A → I) (r : A → J) : ConcaveOn ℝ (laws A) (typePrice f l r) := by
  apply concat_concave _ (typePrice_continuous hf hm l r)
  intro D E _ _ _ _ x y
  rw [typePrice_empirical hf hm,typePrice_empirical hf hm,typePrice_empirical hf hm,
    comp_elim,comp_elim]
  exact empirical_concat hf hm _ _ _ _

theorem corrected_concave (hf : LocalRules f) (hm : Multiplicative f)
    (l : A → I) (r : A → J) : ConcaveOn ℝ (laws A) (corrected f l r) := by
  have h : ContinuousOn (corrected f l r) (laws A) :=
    ((typePrice_continuous hf hm l r).sub
      (continuous_entropy.comp (continuous_marginal l)).continuousOn).sub
      ((continuous_entropy.comp (continuous_marginal r)).div_const 2).continuousOn
  apply concat_concave _ h
  intro D E _ _ _ _ x y
  rw [corrected_empirical hf hm,corrected_empirical hf hm,corrected_empirical hf hm,
    comp_elim,comp_elim]
  exact adjusted_disclosure hf hm _ _ _ _

end ATG.Graphs
