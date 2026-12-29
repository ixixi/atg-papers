module

public import ATG.Graphs.Mixture

/-! Removing the common component from the information bound. The sample space contains just the occupied cells. -/

@[expose] public section
noncomputable section
namespace ATG.Graphs

open ATG.A ATG.Types Filter Topology Real Finset Equiv
open scoped Classical

variable {A I J W : Type} [Fintype A] [Fintype I] [Fintype J] [Fintype W]
  {f : Evaluation} {p : A → ℝ}

omit [Fintype W] in
def branch (c : A → W) (p : A → ℝ) (w : W) (a : A) :=
  (if c a = w then p a else 0) / marginal c p w

omit [Fintype W] in
theorem branch_law (hp : p ∈ laws A) (c : A → W) (w : W) (hw : 0 < marginal c p w) :
    branch c p w ∈ laws A := by
  refine ⟨fun a => div_nonneg (by split <;> simp [hp.1]) hw.le,?_⟩
  simp only [branch,← sum_div]
  exact div_self hw.ne'

theorem branch_sum (c : A → W) (h : ∀ w, 0 < marginal c p w) :
    p = ∑ w, marginal c p w • branch c p w := by
  funext a
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,branch]
  rw [sum_eq_single (c a)]
  · simp only [ite_true]; field_simp [(h (c a)).ne']
  · intro i _ hi
    simp [Ne.symm hi]
  · simp

theorem branch_disclosure (hp : p ∈ laws A) (x : A → I) (c : A → W)
    (hx : ∀ a b, x a = x b → c a = c b) (h : ∀ w, 0 < marginal c p w) :
    disclosureInfo (marginal c p) (branch c p) x p = entropy (marginal c p) := by
  have hb : p ∈ channelLaws c x (fun w => marginal x (branch c p w)) := by
    refine ⟨hp,fun w i => ?_⟩
    simp only [marginal,mul_sum]
    apply sum_congr rfl
    intro a _
    by_cases he : x a = i
    · simp [pair,he,branch]
      change _ = marginal c p w * _
      field_simp [(h w).ne']
    simp [pair,he]
  have he := entropy_channel_sum hb
  rw [observe_congr p (x:=pair c x) (u:=x) (by
    intro a b
    exact ⟨fun e => congrArg Prod.snd e,fun e => Prod.ext (hx a b e) e⟩)] at he
  unfold disclosureInfo
  linarith

@[instance_reducible] def componentFinite (x : A → I) (y : A → J) : Fintype (Component x y) :=
  Fintype.ofSurjective (component x y) Quotient.mk_surjective

attribute [local instance] componentFinite

omit [Fintype I] [Fintype J] in
theorem component_mass (hp : p ∈ laws A) (h : ∀ a, 0 < p a) (x : A → I) (y : A → J)
    (w : Component x y) : 0 < marginal (component x y) p w := by
  obtain ⟨a,rfl⟩ := Quotient.mk_surjective w
  exact (h a).trans_le (le_marginal _ hp a)

theorem residual_bound (hf : Both f) (hp : p ∈ laws A) (h : ∀ a, 0 < p a)
    (x : A → I) (y : A → J) :
    let c := component x y
    gain f x y p = ∑ w, marginal c p w * gain f x y (branch c p w) ∧
    information x y p - entropy (marginal c p) =
      ∑ w, marginal c p w * information x y (branch c p w) ∧
    gain f x y p ≤ alpha f * (information x y p - entropy (marginal c p)) := by
  have ht := component_mass hp h x y
  exact common_mixture hf x y (marginal_mem _ hp) (fun w => branch_law hp _ w (ht w))
    (branch_sum _ ht) (branch_disclosure hp _ _ (fun _ _ e => same_component (Or.inl e)) ht)
    (branch_disclosure hp _ _ (fun _ _ e => same_component (Or.inr e)) ht)
    (branch_disclosure hp _ _ (fun _ _ e => same_component (Or.inl (congrArg Prod.fst e))) ht)

end ATG.Graphs
