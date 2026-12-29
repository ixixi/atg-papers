module

public import ATG.Graphs.Holes

/-! Opposite tests for a marginal and the edge law make the dependence
on the candidate distribution cancel. -/

@[expose] public section
noncomputable section
namespace ATG.Graphs

open ATG.A ATG.Types Filter Topology Real Finset
open scoped Classical

variable {E I J : Type} {d r u v : ℝ}

theorem opposite_tests (hd : 0 ≤ d) (hd' : d < 1) (hr : 0 ≤ r) (hu : 0 ≤ u)
    (hv : v * (1-d) = u * (1-r)) :
    u*(r-d)^2/8 ≤ -u*(-((r-d)/4)+(-((r-d)/4))^2) - v*((r-d)/4+((r-d)/4)^2) := by
  apply le_of_mul_le_mul_right _ (sub_pos.mpr hd')
  have he := congrArg (· * ((r-d)/4+((r-d)/4)^2)) hv
  have h := mul_nonneg hu (mul_nonneg (by linarith : 0 ≤ r+3*d) (sq_nonneg (r-d)))
  linarith only [he,h]

theorem swapped_simple {x : E → I} {y : E → J} (hi : Function.Injective (pair x y)) :
    Function.Injective (pair y x) := fun _ _ h => hi (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))

variable [Fintype E] [Fintype I] [Fintype J] [Nonempty E] [Nonempty I] [Nonempty J]
  {x : E → I} {y : E → J} {p : E → ℝ}

theorem variance_cost (hi : Function.Injective (pair x y)) (hp : p ∈ laws E) :
    (meanSquare J x - (holes E I J)^2) / 8 ≤ relative (marginal x p) + relative p := by
  let z := fun i => (rowMiss J x i - holes E I J)/4
  have h₁ := relative_test (marginal_mem x hp) (fun i => -z i) (by
    intro i
    dsimp [z]
    linarith [rowMiss_nonneg hi i,holes_lt E I J])
  have h₂ := relative_test hp (fun e => z (x e)) (by
    intro e
    dsimp [z]
    linarith [holes_nonneg hi,rowMiss_le J x (x e)])
  rw [← sum_marginal_mul x p z,← sum_marginal_mul x (flat E) (fun i => z i+(z i)^2)] at h₂
  simp only [mul_neg,sum_neg_distrib] at h₁
  have h := sum_le_sum (s:=univ) fun i _ => opposite_tests (holes_nonneg hi)
    (holes_lt E I J) (rowMiss_nonneg hi i) (flat_pos i).le (row_flat J x i)
  rw [← sum_div,variance_formula,sum_sub_distrib] at h
  simp only [neg_mul,sum_neg_distrib] at h
  dsimp [z] at h₁ h₂
  linarith only [h,h₁,h₂]

theorem row_chi (J : Type) [Fintype J] [Nonempty J] (x : E → I) :
    relative (marginal x (flat E)) * (1-holes E I J)^2 ≤ meanSquare J x - (holes E I J)^2 := by
  apply (mul_le_mul_of_nonneg_right (relative_chi (marginal_mem x flat_law)) (sq_nonneg _)).trans
  rw [sum_mul,← variance_formula]
  apply sum_le_sum
  intro i _
  have he : (marginal x (flat E) i - flat I i) * (1-holes E I J) =
      -(flat I i * (rowMiss J x i - holes E I J)) := by linarith only [row_flat J x i]
  rw [div_mul_eq_mul_div,← mul_pow,he,neg_sq,mul_pow]
  exact le_of_eq (by have h := flat_pos i; field_simp)

end ATG.Graphs
