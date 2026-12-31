module

public import ATG.A.CVZ.Powers

/-! Compactness yields exact supporting weights. On zero-weight legs the
uniform distribution is used to keep every relevant logarithm finite. -/

@[expose] public section
noncomputable section
namespace ATG.A.CVZ
open Finset Real Matrix
open scoped Classical
attribute [local instance] rotationCompact

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    {x y b : ℝ} {X : Triple I J K} {p : I → ℝ}

abbrev Distribution (I : Type) [Fintype I] := {p : I → ℝ // Prob p}

local instance distributionCompact (I : Type) [Fintype I] : CompactSpace (Distribution I) := by
  have he : {p : I → ℝ | Prob p} = {p | Subprob p} ∩ {p : I → ℝ | ∑ i, p i = 1} := by
    ext p
    exact ⟨fun h => ⟨h.sub,h.total⟩,fun h => ⟨h.1.pos,h.2⟩⟩
  suffices hc : IsCompact {p : I → ℝ | Prob p} from isCompact_iff_compactSpace.mp hc
  rw [he]
  exact (compact_subprob _).inter_right (isClosed_eq (by fun_prop) continuous_const)

def active (x : ℝ) (p : I → ℝ) := if x = 0 then uniform I else p

theorem Prob.active (h : Prob p) (x : ℝ) : Prob (CVZ.active x p) := by
  have := h.nonempty
  unfold CVZ.active
  split
  · exact prob_uniform I
  exact h

theorem active_eq (x : ℝ) (p : I → ℝ) (i) : active x p i ^ x = p i ^ x := by
  by_cases h : x = 0 <;> simp [active,h]

theorem active_positive (h : Prob p) (i) (hx : p i ^ x ≠ 0) : 0 < active x p i := by
  have := h.nonempty
  unfold active
  split
  · unfold uniform
    positivity
  next hx' =>
    exact lt_of_le_of_ne (h.pos i) (fun he => hx (by rw [← he,zero_rpow hx']))

theorem quantum_pos (hx : 0 ≤ x) (hy : 0 ≤ y) (hb : 0 ≤ b) (hn : X ≠ 0) :
    0 < quantum x y b X := by
  obtain ⟨i,j,k,h⟩ : ∃ i j k, X i j k ≠ 0 := by
    by_contra! h
    exact hn (funext fun i => funext fun j => funext fun k => h i j k)
  have ha : reach X (wire Unit) := by
    refine ⟨fun _ u => (X i j k)⁻¹ * delta i u, fun _ => delta j, fun _ => delta k, ?_⟩
    funext l m n
    simp [localImage,delta, mul_ite,ite_mul,h,wire]
  exact lt_of_lt_of_le (by rw [quantum_mixed hx hy hb (mixed_wire Unit)]; positivity)
    (quantum_mono hx hy hb ha)

variable [DecidableEq I] [DecidableEq J] [DecidableEq K]

abbrev Probe (I : Type) [Fintype I] [DecidableEq I] := unitaryGroup I ℂ × Distribution I

theorem limiting_basis (hn : X ≠ 0) (hx : 0 ≤ x) (hy : 0 ≤ y) (hb : 0 ≤ b) :
    ∃ (U : unitaryGroup I ℂ) (V : unitaryGroup J ℂ) (W : unitaryGroup K ℂ)
      (p : I → ℝ) (q : J → ℝ) (r : K → ℝ), Prob p ∧ Prob q ∧ Prob r ∧
      ∀ i j k, localImage U V W X i j k ≠ 0 →
        1 ≤ orbitValue x y b X * (p i ^ x * (q j ^ y * r k ^ b)) := by
  obtain ⟨hi,hj,hk⟩ := nonempty_of_ne hn
  let D := Probe I × Probe J × Probe K
  let f := fun (d : D) (l : I × J × K) =>
    Complex.normSq (localImage d.1.1 d.2.1.1 d.2.2.1 X l.1 l.2.1 l.2.2)
  let g := fun (d : D) (l : I × J × K) =>
    orbitValue x y b X * (d.1.2.val l.1 ^ x * (d.2.1.2.val l.2.1 ^ y * d.2.2.2.val l.2.2 ^ b))
  have hf (l) : Continuous (fun d => f d l) := by
    unfold f localImage
    apply Complex.continuous_normSq.comp
    refine continuous_finsetSum _ fun i _ => Continuous.mul ?_ (continuous_finsetSum _ fun j _ =>
      Continuous.mul ?_ (continuous_finsetSum _ fun k _ => Continuous.mul ?_ continuous_const))
    · exact (continuous_entry l.1 i).comp (by fun_prop)
    · exact (continuous_entry l.2.1 j).comp (by fun_prop)
    · exact (continuous_entry l.2.2 k).comp (by fun_prop)
  have hg (l) : Continuous (fun d => g d l) := by
    unfold g
    refine continuous_const.mul (Continuous.mul ?_ (Continuous.mul ?_ ?_))
    · exact ((continuous_apply l.1).comp ((continuous_induced_dom (f := Subtype.val)).comp (by fun_prop : Continuous (fun d : D => d.1.2)))).rpow_const (fun _ => Or.inr hx)
    · exact ((continuous_apply l.2.1).comp ((continuous_induced_dom (f := Subtype.val)).comp (by fun_prop : Continuous (fun d : D => d.2.1.2)))).rpow_const (fun _ => Or.inr hy)
    · exact ((continuous_apply l.2.2).comp ((continuous_induced_dom (f := Subtype.val)).comp (by fun_prop : Continuous (fun d : D => d.2.2.2)))).rpow_const (fun _ => Or.inr hb)
  have hg' (d : D) (l) : 0 ≤ g d l :=
    mul_nonneg ((orbit_pos hx hy hb hn).le) (mul_nonneg (rpow_nonneg (d.1.2.property.pos _) _)
      (mul_nonneg (rpow_nonneg (d.2.1.2.property.pos _) _) (rpow_nonneg (d.2.2.2.property.pos _) _)))
  have he (n : ℕ) : ∃ d, ∀ l, f d l ≤ formatFactor X ∧ f d l ≤ formatFactor X * (g d l)^n := by
    obtain ⟨U,V,W,p,q,r,hp,hq,hr,h⟩ := power_witness hn hx hy hb n
    refine ⟨((U,⟨p,hp⟩),(V,⟨q,hq⟩),(W,⟨r,hr⟩)), ?_⟩
    rintro ⟨i,j,k⟩
    exact ⟨(normSq_le_mass (localImage U V W X) i j k).trans
      ((local_mass (unitary_columns U) (unitary_columns V) (unitary_columns W) X).le.trans
        (format_le X)),h i j k⟩
  obtain ⟨⟨⟨U,p⟩,⟨V,q⟩,⟨W,r⟩⟩,h⟩ := compact_power f g hf hg hg'
    ((mass_nonneg X).trans (format_le X)) he
  exact ⟨U,V,W,p.val,q.val,r.val,p.property,q.property,r.property,fun i j k ht =>
    h (i,j,k) (lt_of_le_of_ne (Complex.normSq_nonneg _)
      (Ne.symm (mt Complex.normSq_eq_zero.mp ht)))⟩

theorem orbit_cover (hx : 0 ≤ x) (hy : 0 ≤ y) (hb : 0 ≤ b) (hn : X ≠ 0) :
    ∃ (Y : Triple I J K) (p : I → ℝ) (q : J → ℝ) (r : K → ℝ),
      reach Y X ∧ Cover Y x y b (log (orbitValue x y b X)) p q r := by
  obtain ⟨U,V,W,p,q,r,hp,hq,hr,h⟩ := limiting_basis hn hx hy hb
  refine ⟨localImage U V W X,active x p,active y q,active b r,
    ⟨_,_,_,unitary_inverse U V W X⟩, hp.active x,hq.active y,hr.active b,?_⟩
  intro i j k hijk
  have hh := h i j k hijk
  have hpos := zero_lt_one.trans_le hh
  have ⟨_,hpos'⟩ := mul_ne_zero_iff.mp hpos.ne'
  have ⟨h₁,hpos''⟩ := mul_ne_zero_iff.mp hpos'
  have ⟨h₂,h₃⟩ := mul_ne_zero_iff.mp hpos''
  have hi := active_positive hp i h₁
  have hj := active_positive hq j h₂
  have hk := active_positive hr k h₃
  refine ⟨hi,hj,hk,?_⟩
  rw [← active_eq x p i, ← active_eq y q j, ← active_eq b r k] at hh
  have hz := log_nonneg hh
  rw [log_mul (orbit_pos hx hy hb hn).ne' (by positivity),
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_rpow hi,log_rpow hj,log_rpow hk] at hz
  linarith

/-- The square invertible orbit and arbitrary rectangular restrictions
have the same supremum. The value of the zero tensor is zero. -/
theorem orbit_value_eq (hx : 0 ≤ x) (hy : 0 ≤ y) (hb : 0 ≤ b) (X : Triple I J K) :
    orbitValue x y b X = quantum x y b X := by
  apply le_antisymm (orbit_le hx hy hb _)
  by_cases hn : X = 0
  · rw [hn,quantum_zero]
    exact le_csSup ((samples_bdd hx hy hb _).mono (orbit_subset x y b _)) (Or.inl rfl)
  obtain ⟨Y,p,q,r,hy',h⟩ := orbit_cover hx hy hb hn
  have hu := (quantum_mono hx hy hb hy').trans (h.quantum_le hx hy hb)
  rwa [exp_log (orbit_pos hx hy hb hn)] at hu

omit [DecidableEq I] [DecidableEq J] [DecidableEq K] in
theorem duality (hx : 0 ≤ x) (hy : 0 ≤ y) (hb : 0 ≤ b) (hn : X ≠ 0) :
    ∃ (Y : Triple I J K) (p : I → ℝ) (q : J → ℝ) (r : K → ℝ),
      reach Y X ∧ Cover Y x y b (log (quantum x y b X)) p q r := by
  rw [← orbit_value_eq hx hy hb X]
  exact orbit_cover hx hy hb hn

end ATG.A.CVZ
