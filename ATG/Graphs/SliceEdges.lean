module

public import ATG.Graphs.Residual

/-! Restriction to an arbitrary nonempty set of edges of a side-preserving edge-transitive graph. -/

@[expose] public section
noncomputable section
namespace ATG.Graphs

open ATG.A ATG.Types Filter Topology Real Finset Equiv
open scoped Classical

variable {D E I J : Type} [Fintype D] [Fintype E] [Fintype I] [Fintype J]
  [Nonempty D] {l : E → I} {r : E → J} {f : Evaluation}

def movement (l : E → I) (r : E → J) : Subgroup (Perm E) where
  carrier := {p | Preserves l r p}
  one_mem' := ⟨fun _ _ => Iff.rfl,fun _ _ => Iff.rfl⟩
  mul_mem' := by
    intro p q hp hq
    exact ⟨fun _ _ => (hq.1 _ _).trans (hp.1 _ _),fun _ _ => (hq.2 _ _).trans (hp.2 _ _)⟩
  inv_mem' := by
    intro p hp
    refine ⟨fun a b => ?_,fun a b => ?_⟩
    · simpa using (hp.1 (p⁻¹ a) (p⁻¹ b)).symm
    simpa using (hp.2 (p⁻¹ a) (p⁻¹ b)).symm

omit [Fintype I] [Nonempty D] in
theorem extent_simple {l : D → I} (h : Function.Injective l) :
    extent l = log (Fintype.card D) := by
  rw [extent,volume,card_image_of_injective _ h,card_univ]

omit [Fintype I] [Nonempty D] in
theorem extent_onto {l : E → I} (h : Function.Injective l) {a : D → E}
    (ha : Function.Surjective a) :
    extent (l ∘ a) = log (Fintype.card E) := by
  have ht : univ.image a = univ := by
    ext i
    obtain ⟨d,hd⟩ := ha i
    exact iff_of_true (mem_image.mpr ⟨d,mem_univ _,hd⟩) (mem_univ _)
  rw [extent,volume,← image_image,ht,card_image_of_injective _ h,card_univ]

theorem slice_edges (hf : LocalRules f) (hm : Multiplicative f)
    (hi : Function.Injective (pair l r)) (ht : ∀ a b, MapsEdge l r a b) {p : D → E}
    (hp : Function.Injective p) :
    fee f l r ≤ fee f (l ∘ p) (r ∘ p) +
      3/2 * (log (Fintype.card E) - log (Fintype.card D)) := by
  let G := movement l r
  let a := fun g : G => g.val (p (Classical.arbitrary D))
  have ha : Function.Surjective a := by
    intro e
    obtain ⟨g,hg⟩ := symmetry_move (ht (p (Classical.arbitrary D)) e)
    exact ⟨⟨g.val,g.property⟩,hg⟩
  choose u hu using ha
  have hl : Homogeneous (l ∘ a) := fun g i j he => (g.property.1 _ _).mp he
  have hr : Homogeneous (r ∘ a) := fun g i j he => (g.property.2 _ _).mp he
  have h := reverse_orbit hf hm hl hr (u ∘ p)
  have hs : pair (l ∘ a) (r ∘ a) = pair l r ∘ a := rfl
  have hc : ∀ {K : Type} (x : E → K), (x ∘ a) ∘ (u ∘ p) = x ∘ p := by
    intro K x
    funext d
    simp [hu]
  have hd : extent (pair l r ∘ a) = log (Fintype.card E) := by
    exact extent_onto hi (fun i => ⟨_,hu i⟩)
  rw [hs,hd,hc,hc,hc,extent_simple (hi.comp hp)] at h
  have : Nonempty E := Nonempty.map p ‹Nonempty D›
  exact (fee_le hf hm (l ∘ a) (r ∘ a) l r u
    (fun i j => by simp [hu]) (fun i j => by simp [hu])).trans h

end ATG.Graphs
