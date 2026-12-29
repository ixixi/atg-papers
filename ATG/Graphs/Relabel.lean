module

public import ATG.Graphs.Draw

/-! Relabelling either side leaves the gain unchanged if it retains
all information about the conditional law of the opposite side. -/

@[expose] public section
noncomputable section
namespace ATG.Graphs

open ATG.A ATG.Types Filter Topology Real Finset
open scoped Classical

variable {A I J K U V : Type} [Fintype A] [Fintype I] [Fintype J] [Fintype K]
  [Fintype U] [Fintype V] {f : Evaluation} {p : A → ℝ} {x : A → I} {y : A → J}

omit [Fintype I] [Fintype V] [Fintype K] in
theorem channel_image {c : K → J → ℝ} {b : I → K}
    (h : p ∈ channelLaws x y (c ∘ b)) (g : J → V) :
    p ∈ channelLaws x (g ∘ y) ((fun k => marginal g (c k)) ∘ b) := by
  refine ⟨h.1,fun i j => ?_⟩
  have he (r : A → V) : marginal (pair x r) p (i,j) = marginal (pair r x) p (j,i) := by
    simp [marginal,pair,and_comm]
  have he' (t : J) : marginal (pair y x) p (t,i) = marginal (pair x y) p (i,t) := by
    simp [marginal,pair,and_comm]
  rw [he,joint_transform,Function.comp_apply]
  conv => rhs; rhs; unfold marginal
  simp only [he',h.2,Function.comp_apply,mul_sum,mul_ite,mul_zero]

theorem gain_relabel {b : I → Bool} {d : J → Bool} {c : Bool → J → ℝ} {e : Bool → I → ℝ}
    (hf : Both f) (hl : p ∈ channelLaws x y (c ∘ b)) (hr : p ∈ channelLaws y x (e ∘ d))
    {s : I → U} {t : J → V} (u : U → Bool) (v : V → Bool)
    (hs : u ∘ s = b) (ht : v ∘ t = d) :
    gain f (s ∘ x) (t ∘ y) p = gain f (b ∘ x) (d ∘ y) p := by
  subst b d
  have h₁ : p ∈ channelLaws x y ((c ∘ u) ∘ s) := hl
  have h₂ : p ∈ channelLaws y x ((e ∘ v) ∘ t) := hr
  rw [← gain_refine hf.1.1 hf.1.2 (channel_image h₁ t),← gain_refine_right hf h₂,
    ← gain_refine hf.1.1 hf.1.2 (channel_image hl (v ∘ t)),← gain_refine_right hf hr]

end ATG.Graphs
