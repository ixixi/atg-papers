module

public import ATG.A.CVZ.Support

/-! Dimension bounds, maximally mixed tensors and lower spectral inequalities. -/

@[expose] public section
noncomputable section
namespace ATG.A.CVZ
open Finset Real
open scoped ComplexConjugate

variable {I J K A B C : Type} [Fintype I] [Fintype J] [Fintype K]
  [Fintype A] [Fintype B] [Fintype C]
  {X : Triple I J K} {x y b : ℝ}

def uniform (I : Type) [Fintype I] (_ : I) := (Fintype.card I : ℝ)⁻¹

theorem prob_uniform (I : Type) [Fintype I] [Nonempty I] : Prob (uniform I) := by
  have hc : 0 < (Fintype.card I : ℝ) := by positivity
  exact ⟨fun _ => by unfold uniform; positivity, by simp [uniform,hc.ne']⟩

theorem dimension_cover [Nonempty I] [Nonempty J] [Nonempty K] (x y b : ℝ)
    (X : Triple I J K) : Cover X x y b
    (x * log (Fintype.card I) + y * log (Fintype.card J) + b * log (Fintype.card K))
    (uniform I) (uniform J) (uniform K) := by
  refine ⟨prob_uniform _,prob_uniform _,prob_uniform _,?_⟩
  intro i j k _
  unfold uniform
  refine ⟨by positivity,by positivity,by positivity,?_⟩
  rw [log_inv,log_inv,log_inv]
  linarith

omit [Fintype I] [Fintype J] [Fintype K] in
theorem nonempty_of_ne (h : X ≠ 0) : Nonempty I ∧ Nonempty J ∧ Nonempty K := by
  have he : ∃ i j k, X i j k ≠ 0 := by
    by_contra! he
    exact h (funext fun i => funext fun j => funext fun k => he i j k)
  obtain ⟨i,j,k,_⟩ := he
  exact ⟨⟨i⟩,⟨j⟩,⟨k⟩⟩

theorem samples_bdd (hx : 0 ≤ x) (hy : 0 ≤ y) (hb : 0 ≤ b)
    (X : Triple I J K) : BddAbove (samples x y b X) := by
  by_cases hn : X = 0
  · rw [hn,samples_zero]
    exact bddAbove_singleton
  obtain ⟨hi,hj,hk⟩ := nonempty_of_ne hn
  exact ⟨_,fun _ hv => (dimension_cover x y b X).sample_le hx hy hb hv⟩

theorem quantum_lub (hx : 0 ≤ x) (hy : 0 ≤ y) (hb : 0 ≤ b) (X : Triple I J K) :
    IsLUB (samples x y b X) (quantum x y b X) :=
  isLUB_csSup ⟨_,sample_zero _ _ _ _⟩ (samples_bdd hx hy hb X)

theorem quantum_nonneg (hx : 0 ≤ x) (hy : 0 ≤ y) (hb : 0 ≤ b) (X : Triple I J K) :
    0 ≤ quantum x y b X := (quantum_lub hx hy hb X).1 (sample_zero _ _ _ _)

theorem quantum_mono (hx : 0 ≤ x) (hy : 0 ≤ y) (hb : 0 ≤ b)
    {Y : Triple A B C} (h : reach X Y) : quantum x y b Y ≤ quantum x y b X :=
  csSup_le_csSup (samples_bdd hx hy hb X) ⟨_,sample_zero _ _ _ _⟩ (sample_le h)

theorem quantum_monotone (hx : 0 ≤ x) (hy : 0 ≤ y) (hb : 0 ≤ b) :
    MonotoneLocal (quantum x y b) := by
  intro I J K A B C _ _ _ _ _ _ a d c X
  exact quantum_mono hx hy hb ⟨a,d,c,rfl⟩

theorem quantum_product_le (hx : 0 ≤ x) (hy : 0 ≤ y) (hb : 0 ≤ b)
    (X : Triple I J K) (Y : Triple A B C) :
    quantum x y b X * quantum x y b Y ≤ quantum x y b (grouped X Y) := by
  apply ((quantum_lub hx hy hb X).mul_right (quantum_nonneg hx hy hb Y)).2
  rintro _ ⟨u,hu,rfl⟩
  apply ((quantum_lub hx hy hb Y).mul_left (sample_nonneg hu)).2
  rintro _ ⟨v,hv,rfl⟩
  exact (quantum_lub hx hy hb _).1 (sample_mul hu hv)

theorem quantum_sum_le (hx : 0 ≤ x) (hy : 0 ≤ y) (hb : 0 ≤ b) (hw : x+y+b=1)
    (X : Triple I J K) (Y : Triple A B C) :
    quantum x y b X + quantum x y b Y ≤ quantum x y b (blockSum X Y) := by
  apply le_sub_iff_add_le.mp
  apply (quantum_lub hx hy hb X).2
  intro u hu
  apply le_sub_iff_add_le'.mpr
  apply le_sub_iff_add_le.mp
  apply (quantum_lub hx hy hb Y).2
  intro v hv
  rw [le_sub_iff_add_le']
  exact (quantum_lub hx hy hb _).1 (sample_add hw hu hv)

theorem quantum_dimension [Nonempty I] [Nonempty J] [Nonempty K]
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hb : 0 ≤ b) (X : Triple I J K) :
    quantum x y b X ≤
      (Fintype.card I : ℝ)^x * (Fintype.card J : ℝ)^y * (Fintype.card K : ℝ)^b := by
  have h := (dimension_cover x y b X).quantum_le hx hy hb
  rw [exp_add, exp_add, mul_comm x, mul_comm y, mul_comm b,
    ← rpow_def_of_pos (by positivity), ← rpow_def_of_pos (by positivity),
    ← rpow_def_of_pos (by positivity)] at h
  exact h

def mass (X : Triple I J K) : ℝ := ∑ i, diag X i

theorem mass_cycle (X : Triple I J K) : mass (cycle X) = mass X := by
  simp only [mass, cycle, diag]
  conv_lhs => arg 2; ext; rw [sum_comm]
  rw [sum_comm]

theorem scalar_mass [DecidableEq I] {d : ℝ}
    (h : ∀ i u, rowGram X i u = d * delta i u) :
    mass X = (Fintype.card I : ℝ) * d := by
  have hd (i) : diag X i = d := Complex.ofReal_injective (by rw [diag_eq,h]; simp [delta])
  simp [mass,hd]

theorem scalar_state [DecidableEq I] [Nonempty I] {d m : ℝ} (hd : 0 < d)
    (hm : mass X = m) (h : ∀ i u, rowGram X i u = d * delta i u) :
    Rows ((√m⁻¹ : ℂ) • X) (uniform I) := by
  have he := hm.symm.trans (scalar_mass h)
  have hm' : 0 < m := he.symm ▸ (by positivity : 0 < (Fintype.card I : ℝ) * d)
  intro i u
  rw [rowGram_scale (inv_nonneg.mpr hm'.le), h]
  by_cases hi : i = u
  · have hi' : m⁻¹ * d = (Fintype.card I : ℝ)⁻¹ := by
      rw [he, mul_inv, mul_assoc, inv_mul_cancel₀ hd.ne', mul_one]
    simpa [hi,delta,uniform] using congrArg Complex.ofReal hi'
  · simp [hi,delta]

theorem quantum_mixed [Nonempty I] [Nonempty J] [Nonempty K]
    [DecidableEq I] [DecidableEq J] [DecidableEq K]
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hb : 0 ≤ b) (hm : Mixed X) :
    quantum x y b X =
      (Fintype.card I : ℝ)^x * (Fintype.card J : ℝ)^y * (Fintype.card K : ℝ)^b := by
  apply le_antisymm (quantum_dimension hx hy hb X)
  obtain ⟨d,e,f,hd,he,hf,hi,hj,hk⟩ := hm
  have hs : State ((√(mass X)⁻¹ : ℂ) • X) (uniform I) (uniform J) (uniform K) := by
    refine ⟨prob_uniform _,prob_uniform _,prob_uniform _,scalar_state hd rfl hi,?_,?_⟩
    · exact scalar_state he (mass_cycle X) (by
        intro i j
        rw [← hj, sum_comm]
        rfl)
    · exact scalar_state hf ((mass_cycle (cycle X)).trans (mass_cycle X)) hk
  have h := (quantum_lub hx hy hb X).1 (sample ((reach.refl X).scale _) hs)
  rw [score, entropy_uniform hs.first (fun _ => rfl), entropy_uniform hs.second (fun _ => rfl),
    entropy_uniform hs.third (fun _ => rfl), exp_add, exp_add, mul_comm x, mul_comm y, mul_comm b,
    ← rpow_def_of_pos (by positivity), ← rpow_def_of_pos (by positivity),
    ← rpow_def_of_pos (by positivity)] at h
  exact h

end ATG.A.CVZ
