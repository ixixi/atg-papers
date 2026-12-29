module

public import ATG.Graphs.Dual

/-! A uniform improvement of the variance term, with the retained density in the denominator. -/

@[expose] public section
noncomputable section
namespace ATG.Graphs

open ATG.A ATG.Types Filter Topology Real Finset Equiv
open scoped Classical

variable {E I J : Type} [Fintype E] [Fintype I] [Fintype J]
  [Nonempty E] [Nonempty I] [Nonempty J] {x : E → I} {y : E → J} {p : E → ℝ} {f : Evaluation}

theorem density_cost (hi : Function.Injective (pair x y)) (hp : p ∈ laws E)
    {b : ℝ} (hb : b ∈ Set.Icc (0:ℝ) 1) :
    b*(1-b)/(2*(1-holes E I J)) * (meanSquare J x - (holes E I J)^2) ≤
      (1-b)*relative (marginal x p) + b*relative p := by
  let z := fun i => rowMiss J x i - holes E I J
  have h₁ := exponential_test (marginal_mem x hp) (fun i => -b*z i)
  have h₂ := exponential_test hp (fun e => (1-b)*z (x e))
  rw [← sum_marginal_mul x p (fun i => (1-b)*z i),
    ← sum_marginal_mul x (flat E) (fun i => exp ((1-b)*z i)-1)] at h₂
  have h := sum_le_sum (s:=univ) fun i _ => dual_pair ⟨holes_nonneg hi,holes_lt E I J⟩
    ⟨rowMiss_nonneg hi i,rowMiss_le J x i⟩ (flat_pos i).le (row_flat J x i) hb
  rw [← mul_sum,variance_formula,sum_sub_distrib,← mul_sum,← mul_sum] at h
  have h₃ := add_le_add (mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hb.2))
    (mul_le_mul_of_nonneg_left h₂ hb.1)
  apply h.trans
  apply le_trans (le_of_eq ?_) h₃
  have he : (1-b) * (∑ i, marginal x p i * (-b*z i)) =
      -(b * (∑ i, marginal x p i * ((1-b)*z i))) := by
    rw [mul_sum,mul_sum,← sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    ring
  unfold z at *
  linarith only [he]

def spreadCost (c d : ℝ) := c*(1-c)/(2*(2-c)*(1-d))

theorem spread_row (hi : Function.Injective (pair x y)) (hp : p ∈ laws E)
    {c : ℝ} (hc : c ∈ Set.Icc (0:ℝ) (1/2)) :
    spreadCost c (holes E I J) * (meanSquare J x - (holes E I J)^2) ≤
      (1-c)*relative (marginal x p) + c/2*relative p := by
  let b := c/(2-c)
  have hc' : 0 < 2-c := by linarith [hc.2]
  have hb : b ∈ Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg hc.1 hc'.le,(div_le_one hc').mpr (by linarith [hc.2])⟩
  have hs := mul_le_mul_of_nonneg_left (density_cost hi hp hb) (half_pos hc').le
  have hd := sub_pos.mpr (holes_lt E I J)
  convert hs using 1
  · rw [← mul_assoc]
    congr 1
    unfold spreadCost b
    field_simp
    ring
  unfold b
  field_simp
  ring

theorem loss_spread (hf : Both f) (hi : Function.Injective (pair x y)) :
    coefficient f * (-log (1-holes E I J)) +
      spreadCost (coefficient f) (holes E I J) *
        (meanSquare J x + meanSquare I y - 2*(holes E I J)^2) ≤ loss f x y := by
  obtain ⟨p,hp,_,hm⟩ := loss_minimum hf hi
  have h := spread_row (swapped_simple hi) hp (coefficient_bounds hf)
  rw [← holes_comm E I J] at h
  unfold penalty at hm
  linarith only [hm,h,spread_row hi hp (coefficient_bounds hf)]

theorem spread_le {c d : ℝ} (hc : c ∈ Set.Icc (0:ℝ) (1/2)) (hd : d ∈ Set.Ico (0:ℝ) 1) :
    c/6 ≤ spreadCost c d := by
  have hc' : 0 < 2-c := by linarith [hc.2]
  have hd' := sub_pos.mpr hd.2
  rw [spreadCost,le_div_iff₀ (by positivity)]
  nlinarith [mul_nonneg (mul_nonneg hc.1 hd.1) hc'.le,mul_nonneg hc.1 (sub_nonneg.mpr hc.2)]

end ATG.Graphs
