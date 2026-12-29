module

public import ATG.Graphs.Individual

/-! Removing all null outcomes explicitly and lifting common functions through the support components. -/

@[expose] public section
noncomputable section
namespace ATG.Graphs

open ATG.A ATG.Types Filter Topology Real Finset Equiv
open scoped Classical

open Relation
attribute [local instance] componentFinite

variable {A I J K : Type} {x : A → I} {y : A → J} {p : A → ℝ} {f : Evaluation}

theorem edge_labels_distinct (hi : Function.Injective (pair x y)) {a b : A} (h : a ≠ b) :
    a ≠ b ∧ (x a ≠ x b ∨ y a ≠ y b) := by
  refine ⟨h,?_⟩
  by_contra! he
  exact h (hi (Prod.ext he.1 he.2))

theorem common_factor (w : A → K) (hx : ∀ a b, x a = x b → w a = w b)
    (hy : ∀ a b, y a = y b → w a = w b) :
    ∃ φ : Component x y → K, w = φ ∘ component x y := by
  have h (a b : A) (h : EqvGen (touch x y) a b) : w a = w b := by
    induction h with
    | rel a b h => exact Or.elim h (hx a b) (hy a b)
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂
  exact ⟨Quotient.lift w (fun {a b} => h a b), rfl⟩

variable [Fintype A] [Fintype I] [Fintype J] [Fintype K]

def positiveLaw (p : A → ℝ) (a : {a // 0 < p a}) := p a.val

theorem positive_push (hp : p ∈ laws A) :
    marginal Subtype.val (positiveLaw p) = p := by
  funext a
  by_cases ha : 0 < p a
  · rw [marginal,sum_eq_single (⟨a,ha⟩ : {a // 0 < p a})]
    · simp [positiveLaw]
    · exact fun b _ h => ite_eq_right (fun e => h (Subtype.ext e))
    simp
  have hz := le_antisymm (not_lt.mp ha) (hp.1 a)
  rw [hz,marginal]
  apply sum_eq_zero
  intro b _
  exact ite_eq_right (fun e : b.val = a => ha (e ▸ b.property))

theorem positive_law (hp : p ∈ laws A) : positiveLaw p ∈ laws {a // 0 < p a} := by
  refine ⟨fun a => a.property.le,?_⟩
  have ht := congrArg (fun q : A → ℝ => ∑ a, q a) (positive_push hp)
  change (∑ a, ∑ b : {a // 0 < p a}, if b.val = a then positiveLaw p b else 0) =
    ∑ a, p a at ht
  rw [sum_comm,hp.2] at ht
  simpa using ht

theorem support_equality (hf : System f) (hp : p ∈ laws A) (x : A → I) (y : A → J) :
    let u : {a // 0 < p a} → A := Subtype.val
    let c := component (x ∘ u) (y ∘ u)
    (gain (middle f) x y p = 0 ↔ ComponentProduct (x ∘ u) (y ∘ u) (positiveLaw p)) ∧
    (gain (middle f) x y p = 0 ↔ information x y p =
      entropy (marginal c (positiveLaw p))) ∧
    gain (middle f) x y p ≤ alpha (middle f) *
      (information x y p - entropy (marginal c (positiveLaw p))) := by
  intro u c
  have hq := positive_law hp
  have hx := individual_equality hf hq (fun a => a.property) (x ∘ u) (y ∘ u)
  have hu := (residual_bound hf.2 hq (fun a => a.property) (x ∘ u) (y ∘ u)).2.2
  have hg := gain_push hf.2.1.1 hf.2.1.2 x y u hq
  have hi := information_push x y u (positiveLaw p)
  have he : marginal u (positiveLaw p) = p := positive_push hp
  rw [he] at hg hi
  rw [hg,hi]
  exact ⟨hx.1,hx.2,hu⟩

theorem deficit_refine_right {b : I → K} {c : K → J → ℝ}
    (hf : Both f) (h : p ∈ channelLaws x y (c ∘ b)) :
    deficit f y x p = deficit f y (b ∘ x) p := by
  rw [← deficit_reverse,← deficit_reverse f]
  exact deficit_refine hf.2.1 hf.2.2 h

theorem support_decomposition (hf : Both f) (hp : p ∈ laws A) (x : A → I) (y : A → J) :
    let u : {a // 0 < p a} → A := Subtype.val
    let c := component (x ∘ u) (y ∘ u)
    let q := positiveLaw p
    gain f x y p = ∑ w, marginal c q w * gain f (x ∘ u) (y ∘ u) (branch c q w) ∧
    information x y p - entropy (marginal c q) =
      ∑ w, marginal c q w * information (x ∘ u) (y ∘ u) (branch c q w) := by
  intro u c q
  have hq := positive_law hp
  obtain ⟨h₁,h₂,_⟩ := residual_bound hf hq (fun a => a.property) (x ∘ u) (y ∘ u)
  have hg := gain_push hf.1.1 hf.1.2 x y u hq
  have hi := information_push x y u (positiveLaw p)
  have he : marginal u (positiveLaw p) = p := positive_push hp
  rw [he] at hg hi
  rw [hg,hi]
  exact ⟨h₁,h₂⟩

theorem support_separation (hp : p ∈ laws A) (x : A → I) (y : A → J)
    (h : ¬ComponentProduct (x ∘ (Subtype.val : {a // 0 < p a} → A))
      (y ∘ Subtype.val) (positiveLaw p)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ f : Evaluation, System f → ε < gain (middle f) x y p := by
  have hq := positive_law hp
  obtain ⟨ε,hε,ht⟩ := law_strict hq (fun a => a.property) h
  refine ⟨ε,hε,fun f hf => ?_⟩
  have hg := gain_push hf.2.1.1 hf.2.1.2 x y Subtype.val hq
  rw [positive_push hp] at hg
  exact (ht f hf).trans_eq hg.symm

end ATG.Graphs
