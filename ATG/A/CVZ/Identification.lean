module

public import ATG.A.CVZ.Duality

/-! Identification with the variational formula in marginal spectra over
invertible changes of coordinates. No continuity of eigenvalue choices is
needed. All three unitary diagonalizations can be made simultaneously. -/

@[expose] public section
noncomputable section
namespace ATG.A.CVZ
open Real Matrix
open scoped Classical

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  [DecidableEq I] [DecidableEq J] [DecidableEq K]
  {X T : Triple I J K} {p : I → ℝ} {q : J → ℝ} {r : K → ℝ}
  {x y b : ℝ}

/-- The diagonal of the normalized marginal in a unitary eigenbasis. -/
def Marginal (T : Triple I J K) (p : I → ℝ) : Prop :=
  Prob p ∧ ∃ U : unitaryGroup I ℂ, Rows (move U T) (fun i => mass T * p i)

omit [DecidableEq J] [DecidableEq K] in
theorem marginal_exists (hn : T ≠ 0) : ∃ p, Marginal T p := by
  obtain ⟨U,hU⟩ := diagonalize T
  let Y := move (U⁻¹ : unitaryGroup I ℂ) T
  have hm : mass Y = mass T := move_mass _ (unitary_columns (U⁻¹ : unitaryGroup I ℂ)) _
  have ht := mass_pos hn
  refine ⟨fun i => diag Y i / mass T, ⟨fun i => div_nonneg (diag_nonneg _ _) ht.le,?_⟩,
    U⁻¹,?_⟩
  · rw [← Finset.sum_div,show ∑ i, diag Y i = mass T from hm,div_self ht.ne']
  · simp_rw [mul_div_cancel₀ _ ht.ne']
    exact hU

omit [DecidableEq I] [DecidableEq J] [DecidableEq K] in
theorem rowGram_local (U : I → I → ℂ) {V : J → J → ℂ} {W : K → K → ℂ}
    (hv : Isometric V) (hw : Isometric W) (T : Triple I J K) :
    rowGram (localImage U V W T) = rowGram (move U T) := by
  let Y := cycle (move W (cycle (cycle T)))
  let Z := cycle (cycle (move V (cycle Y)))
  have he : rowGram Z = rowGram T := by
    unfold Z
    rw [preserve_third hv]
    change rowGram Y = _
    exact preserve_second hw _
  funext i j
  change rowGram (move U Z) i j = _
  rw [inner_move,inner_move,he]

omit [Fintype I] [DecidableEq I] [DecidableEq J] [DecidableEq K] in
theorem normalize_rows {Y : Triple I J K} {d : ℝ} (hd : 0 < d)
    (h : Rows Y (fun i => d*p i)) : Rows ((√d⁻¹ : ℂ) • Y) p := by
  intro i j
  rw [rowGram_scale (inv_nonneg.mpr hd.le),h]
  split
  · rw [← Complex.ofReal_mul, inv_mul_cancel_left₀ hd.ne']
  · rw [mul_zero]

theorem normalize_marginals (hn : T ≠ 0) (hm : Marginal T p)
    (hm' : Marginal (cycle T) q) (hm'' : Marginal (cycle (cycle T)) r) :
    ∃ S, reach T S ∧ State S p q r := by
  obtain ⟨hp,U,hU⟩ := hm
  obtain ⟨hq,V,hV⟩ := hm'
  obtain ⟨hr,W,hW⟩ := hm''
  let Y := localImage U V W T
  have hd := mass_pos hn
  have he : reach T Y := ⟨U,V,W,rfl⟩
  refine ⟨_,he.scale (√(mass T)⁻¹ : ℂ),hp,hq,hr,
    normalize_rows (Y := Y) hd ?_, normalize_rows (Y := cycle Y) hd ?_,
    normalize_rows (Y := cycle (cycle Y)) hd ?_⟩
  · intro i j
    unfold Y
    rw [rowGram_local U (unitary_columns V) (unitary_columns W)]
    exact hU i j
  · intro i j
    unfold Y
    rw [local_cycle U V W, rowGram_local V (unitary_columns W) (unitary_columns U)]
    simpa only [mass_cycle] using hV i j
  · intro i j
    unfold Y
    rw [local_cycle U V W,local_cycle V W U,rowGram_local W (unitary_columns U) (unitary_columns V)]
    simpa only [mass_cycle] using hW i j

omit [DecidableEq J] [DecidableEq K] in
theorem unit_marginal (h : Prob p) (hm : mass T = 1) (hr : Rows T p) : Marginal T p := by
  refine ⟨h,1,?_⟩
  rw [move_one,hm]
  simpa only [one_mul] using hr

def orbitEntropies (x y b : ℝ) (X : Triple I J K) : Set ℝ :=
  {v | ∃ (T : Triple I J K) (p : I → ℝ) (q : J → ℝ) (r : K → ℝ),
    Orbit X T ∧ T ≠ 0 ∧ Marginal T p ∧ Marginal (cycle T) q ∧
    Marginal (cycle (cycle T)) r ∧ v = score x y b p q r}

theorem quantum_formula (hx : 0 ≤ x) (hy : 0 ≤ y) (hb : 0 ≤ b) (hn : X ≠ 0) :
    IsLUB (orbitEntropies x y b X) (log (quantum x y b X)) := by
  constructor
  · rintro _ ⟨T,p,q,r,h,ht,hp,hq,hr,rfl⟩
    obtain ⟨S,hs,hS⟩ := normalize_marginals ht hp hq hr
    exact (le_log_iff_exp_le (quantum_pos hx hy hb hn)).mpr
      ((quantum_lub hx hy hb X).1 (sample (h.reach.trans hs) hS))
  · intro L hL
    apply (log_le_iff_le_exp (quantum_pos hx hy hb hn)).mpr
    rw [← orbit_value_eq hx hy hb X]
    apply csSup_le (show (orbitSamples x y b X).Nonempty from ⟨0,Or.inl rfl⟩)
    rintro _ (rfl|⟨T,p,q,r,h,ht,rfl⟩)
    · exact (exp_pos _).le
    have hm := ht.mass_eq
    have hm' := (mass_cycle T).trans hm
    exact exp_le_exp.mpr (hL ⟨T,p,q,r,h,ht.nonzero,
      unit_marginal ht.first hm ht.rows₁,unit_marginal ht.second hm' ht.rows₂,
      unit_marginal ht.third ((mass_cycle (cycle T)).trans hm') ht.rows₃,rfl⟩)

end ATG.A.CVZ
