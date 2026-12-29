module

public import ATG.Graphs.Path

/-! Connected components are indexed by edges. This convention discards
isolated vertices on either side. -/

@[expose] public section
noncomputable section
namespace ATG.Graphs

open Relation
open scoped Classical

variable {E I J : Type}

def touch (x : E → I) (y : E → J) (e d : E) : Prop := x e = x d ∨ y e = y d

abbrev Component (x : E → I) (y : E → J) := Quotient (EqvGen.setoid (touch x y))

def component (x : E → I) (y : E → J) (e : E) : Component x y :=
  Quotient.mk (EqvGen.setoid (touch x y)) e

def Complete (x : E → I) (y : E → J) : Prop := ∀ a b, ∃ e, x e = x a ∧ y e = y b

def Bicliques (x : E → I) (y : E → J) : Prop :=
  ∀ a b, component x y a = component x y b → ∃ e, x e = x a ∧ y e = y b

variable {x : E → I} {y : E → J}

theorem same_component {a b : E} (h : x a = x b ∨ y a = y b) :
    component x y a = component x y b :=
  Quotient.sound (s := EqvGen.setoid (touch x y)) (EqvGen.rel a b h)

theorem no_path_iff : Bicliques x y ↔ ∀ z a b, ¬ Path x y z a b := by
  constructor
  · intro h z a b hp
    have ha : component x y a = component x y z := same_component (Or.inr hp.1)
    have hb : component x y b = component x y z := same_component (Or.inl hp.2.1)
    obtain ⟨e,he,hy⟩ := h a b (ha.trans hb.symm)
    exact hp.2.2 e he hy
  intro h
  have mix {a z b : E} (ha : y a = y z) (hb : x b = x z) :
      ∃ t, x t = x a ∧ y t = y b := by
    by_contra! hn
    exact h z a b ⟨ha,hb,hn⟩
  have both (a b : E) (hab : EqvGen (touch x y) a b) :
      (∃ t, x t = x a ∧ y t = y b) ∧ (∃ t, x t = x b ∧ y t = y a) := by
    induction hab with
    | rel a b h =>
      rcases h with h|h
      · exact ⟨⟨b,h.symm,rfl⟩,a,h,rfl⟩
      exact ⟨⟨a,rfl,h⟩,b,rfl,h.symm⟩
    | refl a => exact ⟨⟨a,rfl,rfl⟩,a,rfl,rfl⟩
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ i j =>
      obtain ⟨⟨p,hp,hq⟩,q,hs,ht⟩ := i
      obtain ⟨⟨u,hu,hv⟩,v,hw,hz⟩ := j
      obtain ⟨z,h₁,h₂⟩ := mix hq hu
      obtain ⟨w,h₃,h₄⟩ := mix hz hs
      exact ⟨⟨z,h₁.trans hp,h₂.trans hv⟩,w,h₃.trans hw,h₄.trans ht⟩
  exact fun a b he => (both a b (Quotient.exact he)).1

theorem component_complete (h : Bicliques x y) (c : Component x y) :
    Complete (fun e : {e // component x y e = c} => x e.val) (fun e => y e.val) := by
  intro a b
  obtain ⟨e,he,hy⟩ := h a.val b.val (a.property.trans b.property.symm)
  exact ⟨⟨e,(same_component (y:=y) (Or.inl he)).trans a.property⟩,he,hy⟩

theorem component_inhabited (c : Component x y) : Nonempty {e // component x y e = c} := by
  obtain ⟨e,he⟩ := Quotient.mk_surjective c
  exact ⟨⟨e,he⟩⟩

end ATG.Graphs
