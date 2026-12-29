module

public import ATG.Graphs.Invariance

/-! Deterministic selection on empirical observations. No complementary
conditional law is required when a test succeeds everywhere. -/

@[expose] public section
noncomputable section
namespace ATG.Graphs

open ATG.A ATG.Types Equiv
open scoped Classical

variable {D E I J : Type} [Fintype D] [Fintype E]

theorem tally_absent (x : D → I) (i : I) (h : ∀ d, x d ≠ i) : tally x i = 0 :=
  Fintype.card_eq_zero_iff.mpr ⟨fun d => h d.val d.property⟩

theorem channel_separate {x : D → I} {y : D → J} {u : E → I} {v : E → J}
    (h : ∀ d e, x d ≠ u e) : SharedChannel x y u v := by
  intro i j
  by_cases hi : ∃ d, x d = i
  · obtain ⟨d,rfl⟩ := hi
    have hu (e : E) : u e ≠ x d := (h d e).symm
    have hv (e : E) : pair u v e ≠ (x d,j) := fun he => hu e (congrArg Prod.fst he)
    rw [tally_absent _ _ hu,tally_absent _ _ hv,mul_zero,zero_mul]
  push Not at hi
  have hy (d : D) : pair x y d ≠ (i,j) := fun he => hi d (congrArg Prod.fst he)
  rw [tally_absent _ _ hi,tally_absent _ _ hy,mul_zero,zero_mul]

variable [Fintype I] [Fintype J] [DecidableEq D] [DecidableEq E]
  [Nonempty D] {f : Evaluation}

theorem premium_accept (hf : Both f) (x : D → I) (y : D → J) (u : E → I) (v : E → J)
    (h : ∀ d e, x d ≠ u e) :
    Fintype.card D * premium f x y ≤ Fintype.card (D ⊕ E) *
      premium f (Sum.elim x u) (Sum.elim y v) := by
  cases isEmpty_or_nonempty E with
  | inl he =>
    let e := (Equiv.sumEmpty D E).symm
    have ht : premium f x y = premium f (Sum.elim x u) (Sum.elim y v) :=
      premium_reindex hf.1.1 hf.1.2 (Sum.elim x u) (Sum.elim y v) e
    rw [Fintype.card_congr e,ht]
  | inr he =>
    exact (le_add_of_nonneg_right (mul_nonneg (by positivity) (premium_nonneg hf u v))).trans
      (premium_disclosure hf.1.1 hf.1.2 (channel_separate h))

variable [Nonempty E]

theorem premium_test (hf : Both f) (x : D → I) (y : D → J) (p : E → D)
    (hp : Function.Injective p) (h : ∀ e d, x (p e) = x d → d ∈ Set.range p) :
    Fintype.card E * premium f (x ∘ p) (y ∘ p) ≤
      Fintype.card D * premium f x y := by
  let A := (Set.range p)ᶜ
  let e : E ⊕ ↥A ≃ D := (sumCongr (ofInjective p hp) (Equiv.refl _)).trans
    (Equiv.Set.sumCompl (Set.range p))
  have he (i : E) (a : A) : x (p i) ≠ x a := fun hh => a.property (h i _ hh)
  have hh := premium_accept hf (x ∘ p) (y ∘ p) (fun a : A => x a) (fun a : A => y a) he
  have hx : Sum.elim (x ∘ p) (fun a : A => x a) = x ∘ e := by
    funext i
    cases i <;> rfl
  have hy : Sum.elim (y ∘ p) (fun a : A => y a) = y ∘ e := by
    funext i
    cases i <;> rfl
  rwa [hx,hy,premium_reindex hf.1.1 hf.1.2,Fintype.card_congr e] at hh

theorem premium_rectangle (hf : Both f) (x : D → I) (y : D → J) (p : E → D)
    (hp : Function.Injective p) (h : ∀ e k d, x (p e) = x d → y (p k) = y d → d ∈ Set.range p) :
    Fintype.card E * premium f (x ∘ p) (y ∘ p) ≤
      Fintype.card D * premium f x y := by
  let A := {d // x d ∈ Set.range (x ∘ p)}
  let u : A → D := Subtype.val
  let v : E → A := fun e => ⟨p e,e,rfl⟩
  have hi : Function.Injective v := fun _ _ hh => hp (congrArg u hh)
  have : Nonempty A := Nonempty.map v ‹Nonempty E›
  have h₁ := premium_test hf x y u Subtype.val_injective (by
    intro a d hd
    exact ⟨⟨d,hd ▸ a.property⟩,rfl⟩)
  have h₂ := premium_test (both_reverse hf) (y ∘ u) (x ∘ u) v hi (by
    intro k a hy
    obtain ⟨e,he⟩ := a.property
    obtain ⟨j,hj⟩ := h e k _ he hy
    exact ⟨j,Subtype.ext hj⟩)
  rw [premium_reverse,premium_reverse] at h₂
  exact h₂.trans h₁

end ATG.Graphs
