module

public import ATG.A.Planar.CompatPrice

@[expose] public section

/-! Moving the whole system by an isometry changes the sites on which
we evaluate it. No invariance of an individual price is assumed. -/

noncomputable section
namespace ATG.A.Network
open OAI.LinearAlgebra.SpectralBooks

def chart (x y z p : Plane) : Plane :=
  z + ((-p 0 / Real.sqrt 3) + (p 1 - 1)) • (x-z) +
      ((-p 0 / Real.sqrt 3) - (p 1 - 1)) • (y-z)

theorem chart_coordinates (x y z : Plane) :
    chart x y z ∘ (xy ∘ triSites left) = ![x,y,z] := by
  have h : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 3)).ne'
  have h₀ : -(-Real.sqrt 3 / 2) / Real.sqrt 3 = 1/2 := by field_simp
  funext i
  fin_cases i
  · change z + (-(-Real.sqrt 3 / 2) / Real.sqrt 3 + (3/2-1)) • (x-z) +
        (-(-Real.sqrt 3 / 2) / Real.sqrt 3 - (3/2-1)) • (y-z) = x
    rw [h₀]
    norm_num
  · change z + (-(-Real.sqrt 3 * 1 / 2) / Real.sqrt 3 + (1/2-1)) • (x-z) +
        (-(-Real.sqrt 3 * 1 / 2) / Real.sqrt 3 - (1/2-1)) • (y-z) = y
    rw [mul_one,h₀]
    norm_num
  · change z + (-(0:ℝ) / Real.sqrt 3 + (1-1)) • (x-z) +
        (-(0:ℝ) / Real.sqrt 3 - (1-1)) • (y-z) = z
    simp

theorem chart_isometry {x y z : Plane} (hxy : dist x y = 1) (hyz : dist y z = 1)
    (hxz : dist x z = 1) : Isometry (chart x y z) := by
  rw [dist_eq_norm] at hxy hyz hxz
  have hi : inner ℝ (x-z) (y-z) = 1/2 := by
    have ht := norm_sub_sq_real (x-z) (y-z)
    rw [sub_sub_sub_cancel_right,hxy,hyz,hxz] at ht
    linarith
  apply isometry_iff_dist_eq.mpr
  intro p q
  let a := -(p 0 - q 0) / Real.sqrt 3
  let b := p 1 - q 1
  have he : chart x y z p - chart x y z q =
      (a+b) • (x-z) + (a-b) • (y-z) := by
    have hu : a+b = (-p 0 / Real.sqrt 3 + (p 1-1)) - (-q 0 / Real.sqrt 3 + (q 1-1)) := by
      unfold a b
      ring
    have hv : a-b = (-p 0 / Real.sqrt 3 - (p 1-1)) - (-q 0 / Real.sqrt 3 - (q 1-1)) := by
      unfold a b
      ring
    rw [hu,hv,sub_smul,sub_smul]
    unfold chart
    abel
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [EuclideanSpace.dist_sq_eq p q, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs,
    sq_abs,dist_eq_norm,he,norm_add_sq_real,norm_smul,norm_smul,Real.norm_eq_abs,
    Real.norm_eq_abs,hxz,hyz,mul_one,mul_one,sq_abs,sq_abs,real_inner_smul_left,
    real_inner_smul_right,hi]
  have ha : a^2 = (p 0 - q 0)^2 / 3 := by
    unfold a
    rw [div_pow,neg_sq,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  unfold b
  linarith

theorem at_triangle {x y z : Plane} (hxy : dist x y = 1) (hyz : dist y z = 1)
    (hxz : dist x z = 1) (H : Compatible) :
    ∃ K : Compatible, ∀ {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
      (X : Triple I J L),
        H.price (triRaw X) ![x,y,z] = K.price (triRaw X) (xy ∘ triSites left) := by
  refine ⟨compatible (H.system.pullback _ (chart_isometry hxy hyz hxz)),?_⟩
  intro I J L _ _ _ X
  change _ = H.price _ (chart x y z ∘ (xy ∘ triSites left))
  rw [chart_coordinates]

end ATG.A.Network
