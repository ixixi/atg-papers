module

public import ATG.A.Planar.Dimensions
public import ATG.A.Planar.Paired
public import TrianglePrices.Strip
public import OAI.LinearAlgebra.SpectralBooks.IntersectingSubmodularity
public import OAI.LinearAlgebra.SpectralBooks.DiagonalMonotonicity
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

/-! The common plane and the normalization factor for four corners. -/

noncomputable section
open scoped Classical
namespace ATG.A.Network
open OAI.LinearAlgebra.SpectralBooks SiteTensor

abbrev Plane := EuclideanSpace ℝ (Fin 2)
local instance : DecidableEq Plane := Classical.decEq _
def xy : Point ↪ Plane where
  toFun a := WithLp.toLp 2 ![a.1,a.2]
  inj' := by
    intro a b h
    exact Prod.ext (congrArg (fun v : Plane => v 0) h) (congrArg (fun v : Plane => v 1) h)

theorem xy_dist (a b : Point) : dist (xy a) (xy b) = length a b := by
  rw [EuclideanSpace.dist_eq,Fin.sum_univ_two,Real.dist_eq,Real.dist_eq,sq_abs,sq_abs]
  rfl

variable (P : SpectralPlacementPrices ℂ Plane)

def planeValue : NetworkValue := fromPlaces P xy xy_dist (TrianglePrices.diagonal_price P)

theorem triple_price (a b c : Point) :
    P.price (Raw.diagonal (Fin 3) ℂ (Fin 2)) ![xy a,xy b,xy c] = semi a b c := by
  rw [TrianglePrices.diagonal_price,dist_comm (xy c),xy_dist,xy_dist,xy_dist]
  rfl

theorem triple_set (a b c : Point) :
    P.diagonal {xy a,xy b,xy c} = semi a b c := by
  have h := triple_price P a b c
  rw [P.price_binaryDiagonal_eq,show (Finset.univ : Finset (Fin 3)) = {0,1,2} by decide] at h
  simpa using h

theorem split_top (a b c d : Point) :
    P.diagonal {xy a,xy b,xy c,xy d} + length a d ≤ semi a b d + semi a c d := by
  let A : Finset Plane := {xy a,xy b,xy d}
  let B : Finset Plane := {xy a,xy c,xy d}
  have hone : (A ∩ B).Nonempty := ⟨xy a, by simp [A,B]⟩
  have h₁ : ({xy a,xy b,xy c,xy d} : Finset Plane) ⊆ A ∪ B := by
    intro x
    simp [A,B]
    tauto
  have h₂ : ({xy a,xy d} : Finset Plane) ⊆ A ∩ B := by
    intro x
    simp [A,B]
    tauto
  have h := (add_le_add (P.diagonal_mono h₁) (P.diagonal_mono h₂)).trans
    (P.intersectingSubmodular hone)
  unfold A B at h
  rwa [P.diagonal_pair,xy_dist,triple_set,triple_set] at h

theorem split_bottom (a b c d z : Point) :
    semi b d z + length a c ≤ P.diagonal {xy a,xy b,xy c,xy d} + semi a c z := by
  let A : Finset Plane := {xy a,xy b,xy c,xy d}
  let B : Finset Plane := {xy a,xy c,xy z}
  have hone : (A ∩ B).Nonempty := ⟨xy a, by simp [A,B]⟩
  have h₁ : ({xy b,xy d,xy z} : Finset Plane) ⊆ A ∪ B := by
    intro x
    simp [A,B]
    tauto
  have h₂ : ({xy a,xy c} : Finset Plane) ⊆ A ∩ B := by
    intro x
    simp [A,B]
    tauto
  have h := (add_le_add (P.diagonal_mono h₁) (P.diagonal_mono h₂)).trans
    (P.intersectingSubmodular hone)
  unfold A B at h
  rwa [P.diagonal_pair,xy_dist,triple_set,triple_set] at h

theorem horizontal :
    length (top left) (top right) = Real.sqrt 3 ∧
    length (ray left 1) (ray right 1) = Real.sqrt 3 := by
  unfold length left right ray top
  dsimp
  norm_num [show -Real.sqrt 3 / 2 - Real.sqrt 3 / 2 = -Real.sqrt 3 by ring]

theorem remote {s : ℝ} (hs : s^2 = 3) (R : ℝ) :
    length (top s) (0,R) = moveRoot R ∧ length (ray s 1) (0,R) = closeRoot R := by
  unfold length top ray moveRoot closeRoot
  dsimp
  constructor <;> congr 1 <;> linear_combination hs / 4

theorem rect_set :
    P.diagonal {xy (top left),xy (ray left 1),xy (top right),xy (ray right 1)} = width := by
  obtain ⟨h₁,h₂⟩ := horizontal
  apply le_antisymm
  · have h := split_top P (top left) (ray left 1) (top right) (ray right 1)
    rw [semi,semi,h₁,h₂,vertical,vertical] at h
    unfold width
    linarith
  · by_contra! h
    unfold width at h
    have he := sub_pos.mpr h
    obtain ⟨R,hR,hr⟩ := root_error (half_pos he)
    have hv : R-1/2 ≤ closeRoot R := by
      unfold closeRoot
      exact Real.le_sqrt_of_sq_le (by linarith)
    have hs : right^2 = 3 := Real.sq_sqrt (by norm_num)
    obtain ⟨hl,hl'⟩ := remote (s := left) (by simp [left]) R
    obtain ⟨hu,hu'⟩ := remote hs R
    have hδ := split_bottom P (top left) (ray left 1) (top right) (ray right 1) (0,R)
    rw [semi,semi,h₁,h₂,hl,hl',hu,hu'] at hδ
    linarith

def triSites (s : ℝ) : Fin 3 → Point := ![top s,ray s 1,center]
def rectSites : Fin 4 → Point := ![top left,ray left 1,top right,ray right 1]

theorem tri_price {s : ℝ} (hs : s^2 = 3) :
    P.price (Raw.diagonal (Fin 3) ℂ (Fin 2)) (xy ∘ triSites s) = 3/2 := by
  rw [show xy ∘ triSites s = ![xy (top s),xy (ray s 1),xy center] by funext i; fin_cases i <;> rfl]
  exact (triple_price P _ _ _).trans (unit_triangle hs)

theorem rect_price :
    P.price (Raw.diagonal (Fin 4) ℂ (Fin 2)) (xy ∘ rectSites) = width := by
  rw [P.price_binaryDiagonal_eq,show (Finset.univ : Finset (Fin 4)) = {0,1,2,3} by decide]
  simpa [rectSites] using rect_set P

theorem tri_distinct (s : ℝ) : Function.Injective (xy ∘ triSites s) := by
  apply xy.injective.comp
  intro i j he
  have hh := congrArg Prod.snd he
  fin_cases i <;> fin_cases j <;> norm_num [triSites,top,ray,center] at hh <;> rfl

theorem rect_distinct : Function.Injective (xy ∘ rectSites) := by
  apply xy.injective.comp
  intro i j he
  have h : -Real.sqrt 3/2 ≠ Real.sqrt 3/2 := by
    linarith [Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 3)]
  fin_cases i <;> fin_cases j <;>
    norm_num [rectSites,top,ray,left,right,Prod.ext_iff,h,h.symm] at he <;> rfl

end ATG.A.Network
