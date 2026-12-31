module

public import ATG.A.CVZ.Rotation

/-! A finite-dimensional Jacobi rotation proof of orthogonalization. Among
unitary changes of basis, maximize the sum of the squared diagonal entries.
A nonzero off-diagonal entry would strictly improve that sum. -/

@[expose] public section
noncomputable section
namespace ATG.A.CVZ
open Finset Real Matrix
open scoped ComplexConjugate Classical
attribute [local instance] rotationCompact

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] [DecidableEq I]
    {i j : I} {s : ℝ} {z : ℂ}

def plane (i j : I) (s : ℝ) (z : ℂ) : Matrix I I ℂ := Matrix.of fun l k =>
  if l = i then s * delta i k + z * delta j k
  else if l = j then s * delta j k - conj z * delta i k
  else delta l k

theorem plane_dot (i j : I) (s : ℝ) (z : ℂ) (l : I) (f : I → ℂ) :
    (∑ k, plane i j s z l k * f k) =
    if l = i then s * f i + z * f j else if l = j then s * f j - conj z * f i else f l := by
  by_cases hl : l = i
  · simp [plane, hl, delta, add_mul, mul_ite, ite_mul, sum_add_distrib]
  by_cases hk : l = j
  · simp [plane, hk, delta, sub_mul, mul_ite, ite_mul, sum_sub_distrib,
      show j ≠ i from hk ▸ hl]
  simp [plane, hl, hk, delta, ite_mul]

theorem plane_unitary (hij : i ≠ j) (he : s^2 + Complex.normSq z = 1) :
    plane i j s z ∈ unitaryGroup I ℂ := by
  have he' : (s : ℂ) * s + z * conj z = 1 := by
    simpa [sq,Complex.mul_conj] using congrArg Complex.ofReal he
  apply mem_unitaryGroup_iff.mpr
  ext l k
  rw [Matrix.mul_apply,plane_dot]
  by_cases hl : l = i
  · subst l
    by_cases hk : k = i
    · subst k; simpa [plane, delta, hij, Ne.symm hij, Matrix.one_apply] using he'
    by_cases hk' : k = j
    · subst k; simp [plane,delta,hij,Ne.symm hij, mul_comm]
    simp [plane,delta,hk,hk',Ne.symm hk]
  by_cases hl' : l = j
  · subst l
    by_cases hk : k = i
    · subst k; simp [plane,delta,hij,Ne.symm hij, mul_comm]
    by_cases hk' : k = j
    · subst k
      simpa [plane,delta,hij,Ne.symm hij, Matrix.one_apply,mul_comm] using he'
    simp [plane,delta,hl,hk,hk',Ne.symm hk']
  by_cases hk : k = i
  · subst k; simp [plane,delta,hl,hl',Ne.symm hl, Ne.symm hl']
  by_cases hk' : k = j
  · subst k; simp [plane,delta,hl,hl',hk,Ne.symm hl, Ne.symm hl']
  by_cases h : k = l <;> simp [plane,delta,hl,hl',hk,hk',h,Ne.symm,Matrix.one_apply]

theorem plane_away (T : Triple I J K) {l : I} (hi : l ≠ i) (hj : l ≠ j) :
    diag (move (plane i j s z) T) l = diag T l := by
  unfold diag move
  simp_rw [plane_dot, ite_eq_right hi, ite_eq_right hj]

theorem plane_improve (T : Triple I J K) (i j : I) (he : s^2 + Complex.normSq z = 1)
    (hz : z ≠ 0) (h : (s : ℂ) * rowGram T i j = (diag T i + 1 : ℂ) * z) :
    diag T i < diag (move (plane i j s z) T) i := by
  have hg : rowGram T j i = conj (rowGram T i j) := by simp [rowGram,mul_comm]
  have hc : (s : ℂ) * rowGram T j i = (diag T i + 1 : ℂ) * conj z := by
    rw [hg]
    simpa using congrArg (starRingEnd ℂ) h
  have he' : diag (move (plane i j s z) T) i =
      s^2 * diag T i + Complex.normSq z * diag T j + 2*(diag T i+1)*Complex.normSq z := by
    apply Complex.ofReal_injective
    rw [diag_eq,inner_move (plane i j s z),plane_dot,ite_eq_left rfl]
    have he'' (u) : (∑ k, conj ((plane i j s z) i k) * rowGram T u k) =
        (s : ℂ) * rowGram T u i + conj z * rowGram T u j := by
      simp [plane, delta, mul_ite,apply_ite conj,ite_mul,add_mul,sum_add_distrib]
    rw [he'',he'',← diag_eq,← diag_eq]
    push_cast
    rw [← Complex.mul_conj]
    linear_combination conj z * h + z * hc
  rw [he']
  have hp : 0 < Complex.normSq z :=
    lt_of_le_of_ne (Complex.normSq_nonneg _) (Ne.symm (mt Complex.normSq_eq_zero.mp hz))
  nlinarith [diag_nonneg T i, diag_nonneg T j, congrArg (fun u => u * diag T i) he]

theorem plane_exists (T : Triple I J K) (i j : I) (hne : rowGram T i j ≠ 0) :
    ∃ (s : ℝ) (z : ℂ), s^2 + Complex.normSq z = 1 ∧
      diag T i < diag (move (plane i j s z) T) i := by
  let u := rowGram T i j / ((diag T i : ℂ) + 1)
  let s := √(1 + Complex.normSq u)⁻¹
  have hp : 0 < 1 + Complex.normSq u := by have := Complex.normSq_nonneg u; positivity
  have hs : 0 < s := by unfold s; positivity
  have hd : (diag T i : ℂ) + 1 ≠ 0 := by
    rw [← Complex.ofReal_one,← Complex.ofReal_add]
    have := diag_nonneg T i
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  have hu : u ≠ 0 := div_ne_zero hne hd
  have he : s^2 + Complex.normSq ((s : ℂ)*u) = 1 := by
    rw [map_mul, Complex.normSq_ofReal, ← sq, ← mul_one (s^2), mul_assoc,one_mul,
      ← mul_add,sq_sqrt (inv_nonneg.mpr hp.le), inv_mul_cancel₀ hp.ne']
  refine ⟨s, (s : ℂ)*u, he, plane_improve T i j he (mul_ne_zero (Complex.ofReal_ne_zero.mpr hs.ne') hu) ?_⟩
  unfold u
  field_simp

omit [DecidableEq I] in
theorem move_mass (U : I → I → ℂ) (hu : Isometric U) (T : Triple I J K) :
    mass (move U T) = mass T := by
  rw [← mass_cycle, ← mass_cycle T]
  exact sum_congr rfl fun i _ => Complex.ofReal_injective (by
    rw [diag_eq, diag_eq, preserve_second hu])

def concentration (T : Triple I J K) := ∑ i, diag T i ^ 2

theorem strict_concentration (T : Triple I J K) (hij : i ≠ j)
    (h : diag T j ≤ diag T i) (hne : rowGram T i j ≠ 0) :
    ∃ U : unitaryGroup I ℂ, concentration T < concentration (move U T) := by
  obtain ⟨s,z,he,ht⟩ := plane_exists T i j hne
  let U : unitaryGroup I ℂ := ⟨plane i j s z, plane_unitary hij he⟩
  let Y := move U T
  change diag T i < diag Y i at ht
  have hs : diag T i ^ 2 + 2*diag T j * (diag Y i - diag T i) < diag Y i ^ 2 := by
    nlinarith
  refine ⟨U, ?_⟩
  have hh : (∑ l, (diag T l ^ 2 + 2*diag T j * (diag Y l - diag T l))) <
      ∑ l, diag Y l ^ 2 := by
    apply sum_lt_sum _ ⟨i, mem_univ _, hs⟩
    intro l _
    by_cases hl : l = i
    · subst l; exact hs.le
    by_cases hl' : l = j
    · subst l; nlinarith [sq_nonneg (diag Y j - diag T j)]
    rw [show diag Y l = diag T l from plane_away T hl hl']
    simp
  have hm : ∑ i, diag Y i = ∑ i, diag T i := move_mass U (unitary_columns U) T
  rw [sum_add_distrib, ← mul_sum, sum_sub_distrib, hm, sub_self, mul_zero,add_zero] at hh
  exact hh

theorem continuous_entry (i j : I) : Continuous (fun U : unitaryGroup I ℂ => U i j) :=
  (continuous_apply_apply i j).comp (continuous_induced_dom (f := Subtype.val))

theorem diagonalize (X : Triple I J K) :
    ∃ U : unitaryGroup I ℂ, Rows (move (U⁻¹ : unitaryGroup I ℂ) X)
      (diag (move (U⁻¹ : unitaryGroup I ℂ) X)) := by
  have hc : Continuous (fun U : unitaryGroup I ℂ => concentration (move U X)) := by
    unfold concentration diag move
    refine continuous_finsetSum _ fun i _ => Continuous.pow
      (continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun k _ => ?_) _
    exact Complex.continuous_normSq.comp (continuous_finsetSum _ fun l _ =>
      (continuous_entry i l).mul continuous_const)
  obtain ⟨U,_,hU⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hc.continuousOn
  refine ⟨U⁻¹, ?_⟩
  rw [inv_inv]
  intro i j
  by_cases he : i = j
  · subst j; rw [ite_eq_left rfl,diag_eq]
  rw [ite_eq_right he]
  have hz (i j) (hne : i ≠ j) (h : diag (move U X) j ≤ diag (move U X) i) :
      rowGram (move U X) i j = 0 := by
    by_contra hn
    obtain ⟨V,hV⟩ := strict_concentration _ hne h hn
    rw [move_mul] at hV
    exact hV.not_ge (hU (Set.mem_univ (V*U)))
  rcases le_total (diag (move U X) j) (diag (move U X) i) with h|h
  · exact hz _ _ he h
  have hc' := congrArg (starRingEnd ℂ) (hz _ _ (Ne.symm he) h)
  simpa [rowGram,mul_comm] using hc'

end ATG.A.CVZ
