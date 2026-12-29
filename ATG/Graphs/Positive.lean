module

public import ATG.Graphs.Alpha

/-! Strict positivity with a single positive lower bound for the
three-edge coefficient over all planar systems. -/

@[expose] public section
noncomputable section
namespace ATG.Graphs

open ATG.A ATG.Types ATG.B Filter Topology Real Finset Equiv
open scoped Classical

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J]
  {p : A → ℝ} {f : Evaluation}

theorem gain_score (f : Evaluation) (x : A → I) (y : A → J)
    (hi : Function.Injective (pair x y)) (p : A → ℝ) :
    gain f x y p = typePrice f x y p - score x y p := by
  rw [gain_formula,entropy_injection _ _ hi,score]
  ring

theorem score_le_typePrice (hf : Both f) (x : A → I) (y : A → J)
    (hi : Function.Injective (pair x y)) (hp : p ∈ laws A) :
    score x y p ≤ typePrice f x y p := by
  have h := gain_nonneg hf x y hp
  rw [gain_score f x y hi] at h
  exact sub_nonneg.mp h

theorem bits_path : Path leftBit rightBit 0 1 2 := by
  refine ⟨rfl,rfl,?_⟩
  intro e
  simp [leftBit,rightBit]
  decide +revert

theorem bits_simple : Function.Injective (pair leftBit rightBit) := by
  intro i j h
  simp [pair,leftBit,rightBit] at h
  omega

theorem bits_three {q : Fin 3 → ℝ} (hq : q ∈ laws (Fin 3)) :
    marginal (pair leftBit rightBit) q = three (q 1) (q 2) := by
  have hs := hq.2
  rw [Fin.sum_univ_three] at hs
  funext ⟨i,j⟩
  cases i <;> cases j <;>
    simp [marginal,pair,Fin.sum_univ_three,leftBit,rightBit,three,ATG.B.Cycle.cell]
  linarith

theorem bits_gain (hf : Both f) {q : Fin 3 → ℝ} (hq : q ∈ laws (Fin 3)) :
    threeGain f (q 1) (q 2) = typePrice f leftBit rightBit q - score leftBit rightBit q := by
  rw [threeGain,← bits_three hq,gain_push hf.1.1 hf.1.2 _ _ _ hq,
    ← gain_score f leftBit rightBit bits_simple]
  rfl

theorem gain_witness [Nonempty A] (hf : Both f) (x : A → I) (y : A → J)
    (hi : Function.Injective (pair x y)) (hp : p ∈ laws A)
    (hm : IsMaxOn (score x y) (laws A) p) {ε : ℝ}
    (h : score x y p + ε < fee f x y) :
    ∃ q ∈ laws A, (∀ e, p e / 2 ≤ q e) ∧ ε / 2 < typePrice f x y q - score x y q := by
  obtain ⟨u,hu,_,he⟩ := price_maximum hf.1.1 hf.1.2 x y
  let q := (1/2:ℝ) • p + (1/2:ℝ) • u
  have hq : q ∈ laws A := convex_laws A hp hu (by norm_num) (by norm_num) (by norm_num)
  refine ⟨q,hq,fun e => ?_,?_⟩
  · simp only [q,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    linarith [hu.1 e]
  have hh : 1/2 * typePrice f x y p + 1/2 * typePrice f x y u ≤ typePrice f x y q :=
    (typePrice_concave hf.1.1 hf.1.2 x y).2 hp hu (by norm_num) (by norm_num) (by norm_num)
  have huq : score x y q ≤ score x y p := hm hq
  linarith only [h,he,hh,huq,score_le_typePrice hf x y hi hp]


theorem alpha_uniform_positive :
    ∃ δ : ℝ, 0 < δ ∧ ∀ f : Evaluation, System f → δ < alpha (middle f) := by
  obtain ⟨p,hp,hm⟩ := exists_max_score leftBit rightBit
  have hpos (e : Fin 3) : 0 < p e := (optimizer_weights leftBit rightBit hp hm e).1
  obtain ⟨ε,hε,hg⟩ := path_gap bits_path bits_simple hp (hpos 0) (hpos 1) (hpos 2)
  refine ⟨p 0 / 2 * (ε / 2),mul_pos (half_pos (hpos 0)) (half_pos hε),?_⟩
  intro f hf
  obtain ⟨q,hq,hv,hu⟩ := gain_witness hf.2 leftBit rightBit bits_simple hp hm (hg f hf)
  rw [← bits_gain hf.2 hq] at hu
  have hs := hq.2
  rw [Fin.sum_univ_three] at hs
  have hz : 0 < q 0 := (half_pos (hpos 0)).trans_le (hv 0)
  have hh := three_upper hf.2 (hq.1 1) (hq.1 2) (by linarith)
  rw [show 1-q 1-q 2 = q 0 by linarith,← mul_div_assoc,le_div_iff₀ hz] at hh
  have he := (mul_le_mul_of_nonneg_right (hv 0) (half_pos hε).le).trans_lt
    (mul_lt_mul_of_pos_left hu hz)
  have ht := mul_le_mul (law_le_one hq 1) (law_le_one hq 2) (hq.1 2) zero_le_one
  rw [one_mul] at ht
  apply he.trans_le
  rw [mul_comm]
  exact hh.trans (mul_le_of_le_one_right (alpha_bounds hf.2).1 ht)

theorem alpha_positive (hf : System f) : 0 < alpha (middle f) := by
  obtain ⟨δ,hd,h⟩ := alpha_uniform_positive
  exact hd.trans (h f hf)

end ATG.Graphs
