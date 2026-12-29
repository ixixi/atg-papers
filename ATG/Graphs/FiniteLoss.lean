module

public import ATG.Graphs.Spread
public import ATG.Graphs.PairCount

/-! The intermediate minimum, the explicit sixth and the comparison between the two sampling constants. -/

@[expose] public section
noncomputable section
namespace ATG.Graphs

open ATG.A ATG.Types Filter Topology Real Finset Equiv
open scoped Classical

variable {E I J : Type} [Fintype E] [Fintype I] [Fintype J] [Nonempty E]
  [Nonempty I] [Nonempty J] {f : Evaluation} {x : E → I} {y : E → J}

theorem penalty_spread (hf : Both f) (hi : Function.Injective (pair x y))
    (hd : 0 < holes E I J) {p : E → ℝ} (hp : p ∈ laws E) :
    spreadCost (coefficient f) (holes E I J) *
      (holes E I J * scatter x y - 2*(holes E I J)^2) ≤ penalty f x y p := by
  rw [scatter_identity hd,penalty]
  have h := spread_row (swapped_simple hi) hp (coefficient_bounds hf)
  rw [← holes_comm E I J] at h
  linarith only [h,spread_row hi hp (coefficient_bounds hf)]

theorem sixth_factor {c d : ℝ} (hc : c ∈ Set.Icc (0:ℝ) (1/2)) (hd : d ∈ Set.Ico (0:ℝ) 1) :
    1/6 ≤ (1-c)/(2*(2-c)*(1-d)) := by
  have hc' : 0 < 2-c := by linarith [hc.2]
  have hd' := sub_pos.mpr hd.2
  rw [le_div_iff₀ (by positivity)]
  linarith only [hc.2,mul_nonneg hd.1 hc'.le]

theorem loss_ratio_sixth (hf : Both f) (hi : Function.Injective (pair x y))
    (h : 0 < holes E I J) :
    coefficient f + coefficient f / 6 * (scatter x y - 2 * holes E I J) ≤
      loss f x y / holes E I J := by
  rw [le_div_iff₀ h]
  have hl : holes E I J ≤ -log (1-holes E I J) := by
    linarith only [log_le_sub_one_of_pos (sub_pos.mpr (holes_lt E I J))]
  obtain ⟨p,hp,_,hm⟩ := loss_minimum hf hi
  have hc := coefficient_bounds hf
  have hn : 0 ≤ holes E I J * scatter x y - 2*(holes E I J)^2 := by
    linarith only [mul_le_mul_of_nonneg_left (scatter_lower h x y) h.le]
  have ha := mul_le_mul_of_nonneg_right
    (spread_le hc ⟨h.le,holes_lt E I J⟩) hn
  linarith only [ha,penalty_spread hf hi h hp,hm,mul_le_mul_of_nonneg_left hl hc.1]

theorem sample_comparison (L : Type) [Fintype L] (hf : Both f) (h : 0 < holes E I J)
    (hl : 1 < sideLength L) :
    squareRate f L * (1-(sideLength L)^2 * scatter x y) ≤
      squareRate f L / (1-holes E I J) *
        max 0 (1-(sideLength L-1)*scatter x y-(sideLength L-1)^2*holes E I J) := by
  have hs := scatter_lower h x y
  have hp : 0 ≤ scatter x y := by linarith
  have hi : 1-(sideLength L)^2 * scatter x y ≤
      1-(sideLength L-1)*scatter x y-(sideLength L-1)^2*holes E I J := by
    have hh := mul_le_mul_of_nonneg_left (show holes E I J ≤ scatter x y by linarith)
      (sq_nonneg (sideLength L-1))
    linarith only [hh,mul_nonneg (show 0 ≤ sideLength L by linarith) hp]
  have hv := square_nonneg hf hl
  have hh : squareRate f L ≤ squareRate f L / (1-holes E I J) := by
    rw [le_div_iff₀ (sub_pos.mpr (holes_lt E I J))]
    linarith only [mul_nonneg hv h.le]
  exact (mul_le_mul_of_nonneg_left (hi.trans (le_max_right _ _)) hv).trans
    (mul_le_mul_of_nonneg_right hh (le_max_left _ _))

end ATG.Graphs
