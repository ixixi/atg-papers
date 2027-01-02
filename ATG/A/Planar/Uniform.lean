module

public import ATG.A.Planar.Orientation

@[expose] public section

/-! One pencil even when the triangle varies with the chosen system. -/

noncomputable section
namespace ATG.A.Network

structure PlacedTriangle where
  H : Compatible
  x : Plane
  y : Plane
  z : Plane
  hxy : dist x y = 1
  hyz : dist y z = 1
  hxz : dist x z = 1

def PlacedTriangle.reposition (T : PlacedTriangle) : Compatible :=
  compatible (T.H.system.pullback _ (chart_isometry T.hxy T.hyz T.hxz))

def PlacedTriangle.read (T : PlacedTriangle) {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    (X : Triple I J K) : ℝ :=
  T.H.price (triRaw X) ![T.x,T.y,T.z]

theorem PlacedTriangle.price_eq (T : PlacedTriangle) {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    (X : Triple I J K) :
    T.reposition.price (triRaw X) (xy ∘ triSites left) = T.read X := by
  change T.H.price _ (chart T.x T.y T.z ∘ (xy ∘ triSites left)) = _
  rw [chart_coordinates]
  rfl

variable {r m : ℕ}

def trianglePrices (D : PlacedTriangle → Prop) (Z : Matrix (Fin r) (Fin m) ℂ) : Set ℝ :=
  {z | ∃ T, D T ∧ z = T.read (columns Z)}

def moved (D : PlacedTriangle → Prop) (K : Compatible) : Prop :=
  ∃ T, D T ∧ K = T.reposition

theorem triangle_prices (D : PlacedTriangle → Prop) (Z : Matrix (Fin r) (Fin m) ℂ) :
    allPrices (moved D) Z = trianglePrices D Z := by
  ext z
  constructor
  · rintro ⟨K,⟨T,hT,rfl⟩,hz⟩
    exact ⟨T,hT,hz.trans (T.price_eq _)⟩
  · rintro ⟨T,hT,hz⟩
    exact ⟨T.reposition,⟨T,hT,rfl⟩,hz.trans (T.price_eq _).symm⟩

def Universal (a : ℕ) (A V : Matrix (Fin r) (Fin m) ℚ) : Prop :=
  ∀ D : PlacedTriangle → Prop, (∃ T, D T) →
    ∀ t : ℂ, t ≠ 0 →
      columns (extend ℂ A + t • extend ℂ V) ≠ 0 ∧
      let g := sInf (trianglePrices D (extend ℂ A + t • extend ℂ V)) -
        sSup (prices LocalRules (extend ℂ A))
      g ∈ Set.Icc (jump (gain a)) ((a:ℝ) / 2) ∧ 0.15 * a - 5.8 < g ∧ (a = 64 → 5 < g)

theorem all_placements {a : ℕ} {A V : Matrix (Fin r) (Fin m) ℚ}
    (h : ∀ D : Compatible → Prop, (∃ H, D H) → BoundsAt a A V D) :
    Universal a A V := by
  intro D hD t ht
  obtain ⟨T,hT⟩ := hD
  obtain ⟨hc,hg⟩ := h (moved D) ⟨T.reposition,T,hT,rfl⟩ t ht
  refine ⟨hc,?_⟩
  rwa [← triangle_prices D]

theorem uniform_triangles (a : ℕ) (ha : 39 ≤ a) :
    ∃ A V : Matrix (Fin (2 ^ (64*a))) (Fin (2 ^ (65*a))) ℚ,
      Uniform A ∧ ClosePencil A V ∧ Universal a A V ∧
      ∀ D : Compatible → Prop, (∃ H, D H) → BoundsAt a A V D := by
  obtain ⟨A,V,hA,hV,h⟩ := compatible_pencil a ha
  exact ⟨A,V,hA,hV,all_placements h,h⟩

end ATG.A.Network
