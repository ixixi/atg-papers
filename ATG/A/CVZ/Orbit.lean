module

public import ATG.A.CVZ.Energy

/-! The square invertible orbit. A scaling factor that vanishes on a zero
slice can be replaced by one when recovering a normalized state. -/

@[expose] public section
noncomputable section
namespace ATG.A.CVZ
open Real Matrix
open scoped Classical

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  [DecidableEq I] [DecidableEq J] [DecidableEq K]
  {X T : Triple I J K} {p : I → ℝ} {q : J → ℝ} {r : K → ℝ}
  {a c d x y b : ℝ}

def Orbit (X T : Triple I J K) : Prop :=
  ∃ (A : Matrix I I ℂ) (B : Matrix J J ℂ) (C : Matrix K K ℂ),
    IsUnit A ∧ IsUnit B ∧ IsUnit C ∧ localImage A B C X = T

theorem Orbit.reach (h : Orbit X T) : CVZ.reach X T := by
  obtain ⟨A,B,C,_,_,_,he⟩ := h
  exact ⟨A,B,C,he⟩

def undo (d a p : ℝ) : ℂ := if p = 0 then 1 else (d * p^(a/2) : ℝ)⁻¹

theorem undo_unit (hd : 0 < d) (a : ℝ) (hp : Prob p) :
    IsUnit (diagonal (fun i => undo d a (p i))) := by
  apply Matrix.isUnit_diagonal.mpr
  have hn (i : I) : undo d a (p i) ≠ 0 := by
    rcases (hp.pos i).eq_or_lt with h|h
    · simp [undo,← h]
    simp only [undo,h.ne',ite_false]
    exact inv_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity))
  exact ⟨⟨_,fun i => (undo d a (p i))⁻¹,funext fun i => mul_inv_cancel₀ (hn i),
    funext fun i => inv_mul_cancel₀ (hn i)⟩,rfl⟩

theorem State.orbit (h : State T p q r)
    {U : unitaryGroup I ℂ} {V : unitaryGroup J ℂ} {W : unitaryGroup K ℂ}
    (hd : 0 < d) (he : localImage U V W X = (√d : ℂ) • dilate a b c p q r T) :
    Orbit X T := by
  let A := diagonal (fun i => undo (√d) a (p i))
  let B := diagonal (fun i => undo 1 b (q i))
  let C := diagonal (fun i => undo 1 c (r i))
  refine ⟨A*U.val,B*V.val,C*W.val,
    (undo_unit (sqrt_pos_of_pos hd) a h.first).mul (Unitary.isUnit_coe (U := U)),
    (undo_unit zero_lt_one b h.second).mul (Unitary.isUnit_coe (U := V)),
    (undo_unit zero_lt_one c h.third).mul (Unitary.isUnit_coe (U := W)),?_⟩
  have he' : localImage (A*U.val) (B*V.val) (C*W.val) X =
      localImage A B C (localImage U V W X) := (local_comp U V W A B C X).symm
  rw [he',he]
  funext i j k
  simp only [A,B,C,localImage,Matrix.diagonal_apply,ite_mul,zero_mul,
    Fintype.sum_ite_eq,Pi.smul_apply,smul_eq_mul,dilate]
  by_cases hn : T i j k = 0
  · simp [hn]
  obtain ⟨hi,hj,hk⟩ := h.support hn
  simp only [undo,hi.ne',hj.ne',hk.ne',ite_false,one_mul,Complex.ofReal_mul]
  have h₁ : ((p i ^ (a/2) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have h₂ : ((q j ^ (b/2) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have h₃ : ((r k ^ (c/2) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have h₄ : (√d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  field_simp

def orbitSamples (x y b : ℝ) (X : Triple I J K) : Set ℝ :=
  {v | v = 0 ∨ ∃ (T : Triple I J K) (p : I → ℝ) (q : J → ℝ) (r : K → ℝ),
    Orbit X T ∧ State T p q r ∧ v = exp (score x y b p q r)}

def orbitValue (x y b : ℝ) (X : Triple I J K) := sSup (orbitSamples x y b X)

theorem orbit_subset (x y b : ℝ) (X : Triple I J K) :
    orbitSamples x y b X ⊆ samples x y b X := by
  rintro v (rfl|⟨T,p,q,r,h,ht,rfl⟩)
  · exact sample_zero _ _ _ _
  exact sample h.reach ht

theorem orbit_le (hx : 0 ≤ x) (hy : 0 ≤ y) (hb : 0 ≤ b) (X : Triple I J K) :
    orbitValue x y b X ≤ quantum x y b X :=
  csSup_le_csSup (samples_bdd hx hy hb _) ⟨0,Or.inl rfl⟩ (orbit_subset _ _ _ _)

theorem le_orbit (hx : 0 ≤ x) (hy : 0 ≤ y) (hb : 0 ≤ b)
    (ho : Orbit X T) (h : State T p q r) :
    exp (score x y b p q r) ≤ orbitValue x y b X :=
  le_csSup ((samples_bdd hx hy hb X).mono (orbit_subset x y b X))
    (Or.inr ⟨T,p,q,r,ho,h,rfl⟩)

theorem orbit_pos (hx : 0 ≤ x) (hy : 0 ≤ y) (hb : 0 ≤ b) (hn : X ≠ 0) :
    0 < orbitValue x y b X := by
  obtain ⟨U,V,W,p,q,r,T,d,hd,h,he⟩ := exists_optimal hn zero_lt_one zero_lt_one zero_lt_one
  exact (exp_pos _).trans_le (le_orbit hx hy hb (h.orbit hd he) h)

end ATG.A.CVZ
