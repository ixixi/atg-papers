module

public import ATG.Graphs.Relative

/-! Row and column defects and the concentration parameter. -/

@[expose] public section
noncomputable section
namespace ATG.Graphs

open ATG.A ATG.Types Filter Topology Real Finset
open scoped Classical

variable {E I J : Type} [Fintype E] [Fintype I] [Fintype J]
  {x : E → I} {y : E → J}

def holes (E I J : Type) [Fintype E] [Fintype I] [Fintype J] :=
  1 - (Fintype.card E:ℝ) / (Fintype.card I * (Fintype.card J:ℝ))

def rowMiss (J : Type) [Fintype J] (x : E → I) (i : I) :=
  1 - (tally x i:ℝ) / Fintype.card J

def meanSquare (J : Type) [Fintype J] (x : E → I) :=
  ∑ i, flat I i * (rowMiss J x i)^2

def scatter (x : E → I) (y : E → J) :=
  (meanSquare J x + meanSquare I y) / holes E I J

theorem holes_comm (E I J : Type) [Fintype E] [Fintype I] [Fintype J] :
    holes E I J = holes E J I := by rw [holes,holes,mul_comm]

theorem holes_nonneg (hi : Function.Injective (pair x y)) : 0 ≤ holes E I J := by
  have h := Fintype.card_le_of_injective _ hi
  rw [Fintype.card_prod] at h
  unfold holes
  rw [← Nat.cast_mul]
  exact sub_nonneg.mpr (div_le_one_of_le₀ (by exact_mod_cast h) (by positivity))

theorem holes_lt (E I J : Type) [Fintype E] [Fintype I] [Fintype J]
    [Nonempty E] [Nonempty I] [Nonempty J] : holes E I J < 1 := by
  unfold holes
  exact sub_lt_self _ (by positivity)

omit [Fintype I] in
theorem rowMiss_nonneg (hi : Function.Injective (pair x y)) (i : I) : 0 ≤ rowMiss J x i := by
  have h : Function.Injective (fun e : {e // x e = i} => y e) := by
    intro a b he
    exact Subtype.ext (hi (Prod.ext (a.property.trans b.property.symm) he))
  have ht : tally x i ≤ Fintype.card J := Fintype.card_le_of_injective _ h
  exact sub_nonneg.mpr (div_le_one_of_le₀ (by exact_mod_cast ht) (by positivity))

omit [Fintype I] in
theorem rowMiss_le (J : Type) [Fintype J] (x : E → I) (i : I) : rowMiss J x i ≤ 1 :=
  sub_le_self _ (by positivity)

variable [Nonempty E] [Nonempty I] [Nonempty J]

theorem row_flat (J : Type) [Fintype J] [Nonempty J] (x : E → I) (i : I) :
    marginal x (flat E) i * (1-holes E I J) = flat I i * (1-rowMiss J x i) := by
  rw [← empirical_marginal,empirical,holes,rowMiss,sub_sub_cancel,sub_sub_cancel,flat]
  field_simp

theorem row_average (J : Type) [Fintype J] [Nonempty J] (x : E → I) :
    ∑ i, flat I i * rowMiss J x i = holes E I J := by
  have h := sum_congr (s₁:=univ) rfl fun i _ => row_flat J x i
  simp only [← sum_mul,(marginal_mem x (flat_law (E:=E))).2,one_mul,mul_sub,mul_one,
    sum_sub_distrib,(flat_law (E:=I)).2] at h
  linarith

theorem variance_formula (J : Type) [Fintype J] [Nonempty J] (x : E → I) :
    ∑ i, flat I i * (rowMiss J x i - holes E I J)^2 = meanSquare J x - (holes E I J)^2 := by
  have e (i : I) : flat I i * (rowMiss J x i - holes E I J)^2 =
      flat I i * (rowMiss J x i)^2 - (flat I i * rowMiss J x i)*(2*holes E I J)
        + flat I i * (holes E I J)^2 := by ring
  simp only [e,sum_add_distrib,sum_sub_distrib,← sum_mul,row_average,(flat_law (E:=I)).2,meanSquare]
  ring

theorem variance_nonneg (J : Type) [Fintype J] [Nonempty J] (x : E → I) :
    (holes E I J)^2 ≤ meanSquare J x := by
  rw [← sub_nonneg,← variance_formula]
  exact sum_nonneg fun i _ => mul_nonneg (flat_pos i).le (sq_nonneg _)

omit [Nonempty E] [Nonempty I] [Nonempty J] in
theorem scatter_identity (h : 0 < holes E I J) (x : E → I) (y : E → J) :
    holes E I J * scatter x y = meanSquare J x + meanSquare I y := by
  rw [scatter,mul_div_cancel₀ _ h.ne']

theorem scatter_lower (h : 0 < holes E I J) (x : E → I) (y : E → J) :
    2*holes E I J ≤ scatter x y := by
  apply le_of_mul_le_mul_left _ h
  have hy := variance_nonneg I y
  rw [← holes_comm E I J] at hy
  rw [scatter_identity h]
  linarith [variance_nonneg J x]

end ATG.Graphs
