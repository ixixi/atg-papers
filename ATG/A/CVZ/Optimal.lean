module

public import ATG.A.CVZ.Axis
public import ATG.A.CVZ.Compact

/-! The three one-leg conditions hold at the same minimizing factorization.
Normalization preserves the minimum inequalities. -/

@[expose] public section
noncomputable section
namespace ATG.A.CVZ
open Finset Real Matrix
open scoped ComplexConjugate Classical

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  {a b c : ℝ} {p : I → ℝ} {q : J → ℝ} {r : K → ℝ}
  {T X : Triple I J K}

omit [Fintype I] [Fintype J] [Fintype K] in
theorem dilate_cycle (a b c : ℝ) (p : I → ℝ) (q : J → ℝ) (r : K → ℝ)
    (T : Triple I J K) :
    cycle (dilate a b c p q r T) = dilate b c a q r p (cycle T) := by
  funext i j k
  simp only [cycle,dilate]
  ring

omit [Fintype I] [Fintype J] [Fintype K] in
theorem dilate_scale (a b c : ℝ) (p : I → ℝ) (q : J → ℝ) (r : K → ℝ)
    (T : Triple I J K) (s : ℂ) :
    dilate a b c p q r (s • T) = s • dilate a b c p q r T := by
  funext i j k
  simp only [dilate, Pi.smul_apply,smul_eq_mul]
  ring

theorem mass_scale {d : ℝ} (hd : 0 ≤ d) (T : Triple I J K) :
    mass ((√d : ℂ) • T) = d * mass T := by
  unfold mass
  rw [mul_sum]
  refine sum_congr rfl fun i _ => Complex.ofReal_injective ?_
  rw [diag_eq,rowGram_scale hd,Complex.ofReal_mul,diag_eq]

theorem local_scale (U : I → I → ℂ) (V : J → J → ℂ) (W : K → K → ℂ)
    (T : Triple I J K) (s : ℂ) :
    localImage U V W (s • T) = s • localImage U V W T := by
  funext i j k
  simp only [localImage,Pi.smul_apply,smul_eq_mul,mul_sum]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  ring

variable [DecidableEq I] [DecidableEq J] [DecidableEq K]

theorem local_mul (U u : unitaryGroup I ℂ) (V v : unitaryGroup J ℂ) (W w : unitaryGroup K ℂ)
    (T : Triple I J K) :
    localImage U V W (localImage u v w T) = localImage (U*u) (V*v) (W*w) T := by
  exact local_comp u v w U V W T

theorem local_one (X : Triple I J K) :
    localImage (1 : unitaryGroup I ℂ) (1 : unitaryGroup J ℂ) (1 : unitaryGroup K ℂ) X = X := by
  funext i j k
  simp [localImage,Matrix.one_apply,ite_mul]

theorem unitary_inverse (U : unitaryGroup I ℂ) (V : unitaryGroup J ℂ) (W : unitaryGroup K ℂ)
    (X : Triple I J K) : localImage (U⁻¹ : unitaryGroup I ℂ) (V⁻¹ : unitaryGroup J ℂ) (W⁻¹ : unitaryGroup K ℂ) (localImage U V W X) = X := by
  rw [local_mul,inv_mul_cancel,inv_mul_cancel,inv_mul_cancel,local_one]

def Optimal (a b c : ℝ) (p : I → ℝ) (q : J → ℝ) (r : K → ℝ) (T : Triple I J K) : Prop :=
  ∀ (U : unitaryGroup I ℂ) (V : unitaryGroup J ℂ) (W : unitaryGroup K ℂ)
    (s : I → ℝ) (t : J → ℝ) (u : K → ℝ) (Y : Triple I J K),
    Subprob s → Subprob t → Subprob u →
    localImage U V W (dilate a b c p q r T) = dilate a b c s t u Y → mass T ≤ mass Y

theorem Optimal.rotate (h : Optimal a b c p q r T) :
    Optimal b c a q r p (cycle T) := by
  intro V W U t u s Y ht hu hs he
  have h' := h U V W s t u (cycle (cycle Y)) hs ht hu (by
    have h'' := congrArg (fun Z => cycle (cycle Z)) he
    simp only [local_cycle V W U,local_cycle W U V,dilate_cycle] at h''
    exact h'')
  simpa only [mass_cycle] using h'

theorem Optimal.normalize (h : Optimal a b c p q r T) {d : ℝ} (hd : 0 < d) :
    Optimal a b c p q r ((√d : ℂ) • T) := by
  intro U V W s t u Y hs ht hu he
  have he' : localImage U V W (dilate a b c p q r T) =
      dilate a b c s t u ((√d⁻¹ : ℂ) • Y) := by
    rw [dilate_scale,local_scale U V W] at he
    rw [dilate_scale,← he,smul_smul,← Complex.ofReal_mul,Real.sqrt_inv,inv_mul_cancel₀
      (by positivity),Complex.ofReal_one,one_smul]
  have hh := h U V W s t u _ hs ht hu he'
  rw [mass_scale (inv_nonneg.mpr hd.le), inv_mul_eq_div] at hh
  rw [mass_scale hd.le, mul_comm]
  exact (le_div_iff₀ hd).mp hh

theorem Optimal.axis (h : Optimal a b c p q r T) (hq : Subprob q) (hr : Subprob r)
    (hT : mass T = 1) : MinimalAxis a p T := by
  intro U s Y hs he
  rw [← hT]
  apply h U 1 1 s q r Y hs hq hr
  funext i j k
  have hx := congrFun (congrFun (congrFun he i) j) k
  have hh := congrArg (fun z : ℂ => (q j ^ (b/2) : ℝ) * ((r k ^ (c/2) : ℝ) * z)) hx
  simp only [move,stretch,mul_sum] at hh
  simp only [localImage, Matrix.UnitaryGroup.one_apply,Matrix.one_apply,ite_mul,one_mul,
    zero_mul,Fintype.sum_ite_eq,dilate]
  convert hh using 1
  · exact sum_congr rfl fun _ _ => by ring
  · ring

theorem Optimal.state (h : Optimal a b c p q r T)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hp : Subprob p) (hq : Subprob q) (hr : Subprob r) (ht : mass T = 1) :
    State T p q r := by
  have h' := (mass_cycle T).trans ht
  have h'' := (mass_cycle (cycle T)).trans h'
  have hx := minimal_axis_state ha hp ht (h.axis hq hr ht)
  have hy := minimal_axis_state hb hq h' (h.rotate.axis hr hp h')
  have hz := minimal_axis_state hc hr h'' (h.rotate.rotate.axis hp hq h'')
  exact ⟨hx.1,hy.1,hz.1,hx.2,hy.2,hz.2⟩

theorem exists_optimal (hn : X ≠ 0) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ∃ (U : unitaryGroup I ℂ) (V : unitaryGroup J ℂ) (W : unitaryGroup K ℂ)
      (p : I → ℝ) (q : J → ℝ) (r : K → ℝ) (T : Triple I J K) (d : ℝ),
      0 < d ∧ State T p q r ∧
      localImage U V W X = (√d : ℂ) • dilate a b c p q r T := by
  obtain ⟨hi,hj,hk⟩ := nonempty_of_ne hn
  obtain ⟨⟨⟨U,p⟩,⟨V,q⟩,⟨W,r⟩,T⟩,he,hmin⟩ := minimum_match X ha hb hc
  change localImage U V W X = dilate a b c p.val q.val r.val T at he
  have hT : T ≠ 0 := by
    intro ht
    apply hn
    rw [← unitary_inverse U V W X,he,ht]
    funext i j k
    simp [dilate,localImage]
  have hd := mass_pos hT
  have h : Optimal a b c p.val q.val r.val T := by
    intro A B C s t u Y hs ht hu hY
    apply hmin ((A*U,⟨s,hs⟩),(B*V,⟨t,ht⟩),(C*W,⟨u,hu⟩),Y)
    change localImage (A*U) (B*V) (C*W) X = _
    rw [← local_mul,he]
    exact hY
  have H := h.normalize (inv_pos.mpr hd)
  refine ⟨U,V,W,p.val,q.val,r.val,_,mass T,hd,
    H.state ha hb hc p.property q.property r.property (by
      rw [mass_scale (inv_nonneg.mpr hd.le),inv_mul_cancel₀ hd.ne']),?_⟩
  rw [dilate_scale, smul_smul,← Complex.ofReal_mul,Real.sqrt_inv,mul_inv_cancel₀
    (by positivity),Complex.ofReal_one,one_smul,he]

end ATG.A.CVZ
