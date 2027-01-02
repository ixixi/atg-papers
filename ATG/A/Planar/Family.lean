module

public import ATG.A.Planar.Direct

@[expose] public section

/-! The price gap on a family of actual spectral placements.
The family may be chosen after the parameter. -/

noncomputable section
namespace ATG.A.Network
open OAI.LinearAlgebra.SpectralBooks

abbrev System := SpectralPlacementPrices ℂ Plane

def onTriangle (P : System) : Evaluation := triangle (planeValue P) left

def family (D : System → Prop) (f : Evaluation) : Prop :=
  ∃ P, D P ∧ @f = @onTriangle P

theorem member_ordinary (D : System → Prop) (f : Evaluation) (hf : family D f) :
    Ordinary f := by
  obtain ⟨P,_,he⟩ := hf
  change @f = @onTriangle P at he
  subst f
  exact plane_ordinary P

theorem family_nonempty {D : System → Prop} (h : ∃ P, D P) :
    ∃ f : Evaluation, family D f := by
  obtain ⟨P,hP⟩ := h
  exact ⟨onTriangle P, P, hP, rfl⟩

def Gap (a : ℕ) : Prop :=
  ∃ A V : Matrix (Fin (2 ^ (64*a))) (Fin (2 ^ (65*a))) ℚ,
    Uniform A ∧ ClosePencil A V ∧
    ∀ t : ℂ, t ≠ 0 → ∀ D : System → Prop, (∃ P, D P) →
      (∀ P, D P → 0 < onTriangle P (columns (extend ℂ A + t • extend ℂ V))) ∧
      let g := sInf (prices (family D) (extend ℂ A + t • extend ℂ V)) -
        sSup (prices LocalRules (extend ℂ A))
      g ∈ Set.Icc (jump (gain a)) ((a:ℝ) / 2) ∧ 0.15 * a - 5.8 < g ∧ (a = 64 → 5 < g)

theorem placement_gap (a : ℕ) (ha : 39 ≤ a) : Gap a := by
  obtain ⟨A,V,hA,hV,h⟩ := ordinary_band a ha
  refine ⟨A,V,hA,hV,?_⟩
  intro t ht D hD
  obtain ⟨hp,hg⟩ := h t ht (family D) (family_nonempty hD) (member_ordinary D)
  obtain ⟨_,hl,hj⟩ := linear_gain a ha
  refine ⟨fun P hP => hp _ ⟨P,hP,rfl⟩, hg, hl.trans_le (hj.trans hg.1), ?_⟩
  rintro rfl
  exact jump64.trans_le hg.1

end ATG.A.Network
