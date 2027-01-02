module

public import ATG.A.Planar.Uniform

@[expose] public section

/-! Geometric interpretations of the cuts and the two quantitative
consequences of the uniform theorem. -/

noncomputable section
namespace ATG.A.Network

theorem linePattern_iff (a b c d : Bool) : linePattern a b c d ↔
    ∃ u v r : ℝ,
    sideOf r (-Real.sqrt 3/2 * u + v/2) = a ∧
    sideOf r (-Real.sqrt 3/2 * u - v/2) = b ∧
    sideOf r ( Real.sqrt 3/2 * u + v/2) = c ∧
    sideOf r ( Real.sqrt 3/2 * u - v/2) = d := by
  constructor
  · rintro ⟨x,y,z,w,t,he,hx,hy,hz,hw⟩
    have hp : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 3)).ne'
    have hd : Real.sqrt 3/2 * ((z-x)/Real.sqrt 3) = (z-x)/2 := by field_simp
    have hn : -Real.sqrt 3/2 * ((z-x)/Real.sqrt 3) = -(z-x)/2 := by field_simp
    refine ⟨(z-x)/Real.sqrt 3,x-y,t-(x+w)/2,?_⟩
    rw [hn,hd,← hx,← hy,← hz,← hw]
    simp only [sideOf,decide_eq_decide]
    constructor
    · constructor <;> intro h <;> linarith
    constructor
    · constructor <;> intro h <;> linarith
    constructor <;> constructor <;> intro h <;> linarith
  · rintro ⟨u,v,r,ha,hb,hc,hd⟩
    exact ⟨_,_,_,_,r,by ring,ha,hb,hc,hd⟩

def standard (H : Compatible) : PlacedTriangle where
  H := H
  x := xy (top left)
  y := xy (ray left 1)
  z := xy center
  hxy := by rw [xy_dist,vertical]
  hyz := by
    rw [xy_dist]
    unfold length ray left center
    dsimp
    norm_num [div_pow]
  hxz := by
    rw [xy_dist]
    unfold length top left center
    dsimp
    norm_num [div_pow]

variable {r m : ℕ}

def Exceeds (K : ℝ) (A V : Matrix (Fin r) (Fin m) ℚ) : Prop :=
  ∀ D : PlacedTriangle → Prop, (∃ T, D T) → ∀ t : ℂ, t ≠ 0 →
    K < sInf (trianglePrices D (extend ℂ A + t • extend ℂ V)) -
      sSup (prices LocalRules (extend ℂ A))

theorem universal_unbounded (K : ℝ) :
    ∃ a₀ : ℕ, ∀ a : ℕ, a₀ ≤ a →
      ∃ A V : Matrix (Fin (2 ^ (64*a))) (Fin (2 ^ (65*a))) ℚ,
        Uniform A ∧ ClosePencil A V ∧ Universal a A V ∧ Exceeds K A V := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((K + 5.8) / 0.15)
  refine ⟨max n 39,?_⟩
  intro a ha
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp ha
  obtain ⟨A,V,hA,hV,hu,_⟩ := uniform_triangles a h₂
  refine ⟨A,V,hA,hV,hu,?_⟩
  intro D hD t ht
  apply lt_trans _ (hu D hD t ht).2.2.1
  have hh : (n:ℝ) ≤ a := by exact_mod_cast h₁
  have htgt := (div_lt_iff₀ (by norm_num : (0:ℝ) < 0.15)).mp hn
  linarith only [hh,htgt]

theorem universal_five :
    ∃ A V : Matrix (Fin (2 ^ (64*64))) (Fin (2 ^ (65*64))) ℚ,
      Uniform A ∧ ClosePencil A V ∧ Universal 64 A V ∧ Exceeds 5 A V := by
  obtain ⟨A,V,hA,hV,hu,_⟩ := uniform_triangles 64 (by decide)
  exact ⟨A,V,hA,hV,hu,fun D hD t ht => (hu D hD t ht).2.2.2 rfl⟩

open OAI.LinearAlgebra.SpectralBooks
local instance : DecidableEq Plane := Classical.decEq _

theorem centered_diagonal (P : System) :
    P.diagonal {xy (top left),xy (ray left 1),xy (top right),xy (ray right 1),xy center} =
      width := by
  let A : Finset Plane :=
    {xy (top left),xy (ray left 1),xy (top right),xy (ray right 1)}
  let B : Finset Plane := {xy (top left),xy (ray right 1),xy center}
  have h : (A ∩ B).Nonempty := ⟨xy (top left),by simp [A,B]⟩
  have h₁ : ({xy (top left),xy (ray left 1),xy (top right),xy (ray right 1),xy center} :
       Finset Plane) ⊆ A ∪ B := by
    intro x
    simp [A,B]
  have h₂ : ({xy (top left),xy (ray right 1)} : Finset Plane) ⊆ A ∩ B := by
    intro x
    simp [A,B]
    tauto
  have hh := (add_le_add (P.diagonal_mono h₁) (P.diagonal_mono h₂)).trans
    (P.intersectingSubmodular h)
  have he : length (top left) (ray right 1) = 2 := by
    unfold length top ray left right
    dsimp
    norm_num [show -Real.sqrt 3 / 2 - Real.sqrt 3 / 2 = -Real.sqrt 3 by ring]
  have hB : semi (top left) (ray right 1) center = 2 := by
    rw [semi,he]
    unfold length top ray left right center
    dsimp
    norm_num [div_pow]
  unfold A B at hh
  rw [P.diagonal_pair,xy_dist,he,rect_set,triple_set,hB] at hh
  apply le_antisymm (le_of_add_le_add_right hh)
  rw [← rect_set P]
  apply P.diagonal_mono
  intro x
  simp
  tauto

end ATG.A.Network
