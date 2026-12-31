module

public import ATG.A.CVZ.Balance
public import ATG.A.CVZ.Rotation


/-! Compact sublevels of the finite-parameter diagonal scaling problem. -/

@[expose] public section
noncomputable section
namespace ATG.A.CVZ
open Finset Real Matrix
open scoped Classical ComplexConjugate

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

abbrev Simplex (I : Type) [Fintype I] := {p : I → ℝ // Subprob p}

theorem compact_subprob (I : Type) [Fintype I] :
    IsCompact {p : I → ℝ | Subprob p} := by
  have hc : IsCompact (Set.Icc (0 : I → ℝ) 1) := isCompact_Icc
  refine hc.of_isClosed_subset ?_ ?_
  · have he : {p : I → ℝ | Subprob p} = Set.Ici (0 : I → ℝ) ∩
        {p : I → ℝ | ∑ i, p i ≤ 1} := by
      ext p
      exact ⟨fun h => ⟨h.pos,h.total⟩,fun h => ⟨h.1,h.2⟩⟩
    rw [he]
    exact isClosed_Ici.inter (isClosed_le (by fun_prop) continuous_const)
  · exact fun p hp => ⟨hp.pos,hp.one⟩

local instance simplexCompact (I : Type) [Fintype I] : CompactSpace (Simplex I) :=
  isCompact_iff_compactSpace.mp (compact_subprob I)

theorem continuous_mass : Continuous (mass (I := I) (J := J) (K := K)) := by
  unfold mass diag
  fun_prop

theorem compact_mass (c : ℝ) : IsCompact {T : Triple I J K | mass T ≤ c} := by
  have hc : IsCompact (Metric.closedBall (0 : Triple I J K) (√c)) :=
    isCompact_closedBall _ _
  refine hc.of_isClosed_subset (isClosed_le continuous_mass continuous_const) ?_
  intro T hT
  rw [Metric.mem_closedBall,dist_zero_right]
  refine (pi_norm_le_iff_of_nonneg (sqrt_nonneg c)).mpr fun i =>
    (pi_norm_le_iff_of_nonneg (sqrt_nonneg c)).mpr fun j =>
    (pi_norm_le_iff_of_nonneg (sqrt_nonneg c)).mpr fun k => ?_
  exact Real.le_sqrt_of_sq_le (by
    rw [← Complex.normSq_eq_norm_sq]
    exact (normSq_le_mass T i j k).trans hT)

def dilate (a b c : ℝ) (p : I → ℝ) (q : J → ℝ) (r : K → ℝ)
    (T : Triple I J K) : Triple I J K := fun i j k =>
  (p i ^ (a/2) : ℝ) * ((q j ^ (b/2) : ℝ) * ((r k ^ (c/2) : ℝ) * T i j k))

variable [DecidableEq I] [DecidableEq J] [DecidableEq K]

attribute [local instance] rotationCompact

abbrev Frame (I : Type) [Fintype I] [DecidableEq I] := unitaryGroup I ℂ × Simplex I

abbrev Parameters (I J K : Type) [Fintype I] [Fintype J] [Fintype K]
    [DecidableEq I] [DecidableEq J] [DecidableEq K] :=
  Frame I × Frame J × Frame K × Triple I J K

def Matches (X : Triple I J K) (a b c : ℝ) (z : Parameters I J K) : Prop :=
  localImage z.1.1 z.2.1.1 z.2.2.1.1 X =
    dilate a b c z.1.2.val z.2.1.2.val z.2.2.1.2.val z.2.2.2

theorem closed_matches (X : Triple I J K) {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) : IsClosed {z | Matches X a b c z} := by
  have H (A : Type) [Fintype A] [DecidableEq A] (i j : A) :
      Continuous (fun U : unitaryGroup A ℂ => U i j) :=
    (continuous_apply_apply i j).comp (continuous_induced_dom (f := Subtype.val))
  have H' (A : Type) [Fintype A] (i : A) {e : ℝ} (he : 0 < e) :
      Continuous (fun p : Simplex A => p.val i ^ (e/2)) :=
    ((continuous_apply i).comp (continuous_induced_dom (f := Subtype.val))).rpow_const
      (fun _ => Or.inr (by positivity : 0 ≤ e/2))
  apply isClosed_eq
  · refine continuous_pi fun i => continuous_pi fun j => continuous_pi fun k => ?_
    unfold localImage
    refine continuous_finsetSum _ fun l _ => Continuous.mul ?_ (continuous_finsetSum _ fun m _ =>
      Continuous.mul ?_ (continuous_finsetSum _ fun n _ => Continuous.mul ?_ continuous_const))
    · exact (H I i l).comp (continuous_fst.comp continuous_fst)
    · exact (H J j m).comp (continuous_fst.comp (continuous_fst.comp continuous_snd))
    · exact (H K k n).comp (continuous_fst.comp (continuous_fst.comp
        (continuous_snd.comp continuous_snd)))
  · refine continuous_pi fun i => continuous_pi fun j => continuous_pi fun k => ?_
    unfold dilate
    refine Continuous.mul ?_ (Continuous.mul ?_ (Continuous.mul ?_ (by fun_prop)))
    · exact Complex.continuous_ofReal.comp ((H' I i ha).comp (continuous_snd.comp continuous_fst))
    · exact Complex.continuous_ofReal.comp ((H' J j hb).comp
        (continuous_snd.comp (continuous_fst.comp continuous_snd)))
    · exact Complex.continuous_ofReal.comp ((H' K k hc).comp
        (continuous_snd.comp (continuous_fst.comp (continuous_snd.comp continuous_snd))))

theorem initial_match [Nonempty I] [Nonempty J] [Nonempty K]
    (X : Triple I J K) (a b c : ℝ) : ∃ z, Matches X a b c z := by
  let p := uniform I
  let q := uniform J
  let r := uniform K
  let T := fun i j k => (((r k)^(c/2) : ℝ) : ℂ)⁻¹ *
    ((((q j)^(b/2) : ℝ) : ℂ)⁻¹ * ((((p i)^(a/2) : ℝ) : ℂ)⁻¹ * X i j k))
  refine ⟨((1,⟨p,(prob_uniform _).sub⟩),(1,⟨q,(prob_uniform _).sub⟩),
    (1,⟨r,(prob_uniform _).sub⟩),T),?_⟩
  unfold Matches
  funext i j k
  simp only [localImage,UnitaryGroup.one_apply, Matrix.one_apply,ite_mul,one_mul,zero_mul,
    Fintype.sum_ite_eq,dilate,T]
  rw [mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr (by unfold r uniform; positivity)),
    mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr (by unfold q uniform; positivity)),
    mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr (by unfold p uniform; positivity))]

theorem minimum_match [Nonempty I] [Nonempty J] [Nonempty K]
    (X : Triple I J K) {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ∃ z, Matches X a b c z ∧ ∀ y, Matches X a b c y → mass z.2.2.2 ≤ mass y.2.2.2 := by
  obtain ⟨w,hw⟩ := initial_match X a b c
  let R := mass w.2.2.2
  let s := (Set.univ : Set (Frame I)) ×ˢ (Set.univ : Set (Frame J)) ×ˢ
    (Set.univ : Set (Frame K)) ×ˢ {T : Triple I J K | mass T ≤ R}
  have hs : IsCompact s := isCompact_univ.prod
    (isCompact_univ.prod (isCompact_univ.prod (compact_mass R)))
  have h := hs.inter_right (closed_matches X ha hb hc)
  obtain ⟨z,hz,hmin⟩ := h.exists_isMinOn
    ⟨w,⟨⟨trivial,trivial,trivial,show mass w.2.2.2 ≤ R from le_rfl⟩,hw⟩⟩
    (f := fun z => mass z.2.2.2) (continuous_mass.comp (by fun_prop)).continuousOn
  refine ⟨z,hz.2,?_⟩
  intro y hy
  rcases le_total (mass y.2.2.2) R with he|he
  · exact hmin ⟨⟨trivial,trivial,trivial,he⟩,hy⟩
  exact le_trans hz.1.2.2.2 he

end ATG.A.CVZ
