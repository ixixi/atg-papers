module

public import ATG.A.Planar.Compatible

@[expose] public section

/-! The separation for every compatible ordinary system with unit wire law. -/

noncomputable section
namespace ATG.A.Network

def placements (D : Compatible → Prop) (P : System) : Prop :=
  ∃ H, D H ∧ P = H.system

variable {r m : ℕ}

def allPrices (D : Compatible → Prop) (Z : Matrix (Fin r) (Fin m) ℂ) : Set ℝ :=
  {z | ∃ H, D H ∧ z = H.price (triRaw (columns Z)) (xy ∘ triSites left)}

theorem placement_prices (D : Compatible → Prop) (Z : Matrix (Fin r) (Fin m) ℂ) :
    planePrices (placements D) Z = allPrices D Z := by
  ext z
  constructor
  · rintro ⟨P,⟨H,hH,rfl⟩,hz⟩
    exact ⟨H,hH,hz⟩
  · rintro ⟨H,hH,hz⟩
    exact ⟨H.system,⟨H,hH,rfl⟩,hz⟩

def BoundsAt (a : ℕ) (A V : Matrix (Fin r) (Fin m) ℚ) (D : Compatible → Prop) : Prop :=
  ∀ t : ℂ, t ≠ 0 →
    columns (extend ℂ A + t • extend ℂ V) ≠ 0 ∧
    let g := sInf (allPrices D (extend ℂ A + t • extend ℂ V)) -
      sSup (prices LocalRules (extend ℂ A))
    g ∈ Set.Icc (jump (gain a)) ((a:ℝ) / 2) ∧ 0.15 * a - 5.8 < g ∧ (a = 64 → 5 < g)

theorem compatible_pencil (a : ℕ) (ha : 39 ≤ a) :
    ∃ A V : Matrix (Fin (2 ^ (64*a))) (Fin (2 ^ (65*a))) ℚ,
      Uniform A ∧ ClosePencil A V ∧ ∀ D : Compatible → Prop, (∃ H, D H) → BoundsAt a A V D := by
  obtain ⟨A,V,hA,hV,h⟩ := uniform_pencil a ha
  refine ⟨A,V,hA,hV,?_⟩
  intro D hD t ht
  obtain ⟨H,hH⟩ := hD
  have hp : placements D H.system := ⟨H,hH,rfl⟩
  obtain ⟨hu,hg⟩ := h (placements D) ⟨H.system,hp⟩ t ht
  refine ⟨?_,?_⟩
  · intro he
    have hpos := hu H.system hp
    rw [he] at hpos
    have hl := (ordinary_rules (plane_ordinary H.system)).1
    exact (ne_of_gt hpos) (zero_price hl.1 hl.2.2)
  · rwa [← placement_prices D]

end ATG.A.Network
