module

public import ATG.A.CVZ.Optimal

/-! The mass of a minimal factorization is controlled by the entropy of the
normalized tensor. This avoids any regularity assumptions on the optimum. -/

@[expose] public section
noncomputable section
namespace ATG.A.CVZ
open Finset Real Matrix
open scoped ComplexConjugate Classical

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  {a b c d : ℝ} {p : I → ℝ} {q : J → ℝ} {r : K → ℝ}
  {T X : Triple I J K}

omit [Fintype I] in
theorem Rows.diag_eq {T : Triple I J K} {p : I → ℝ} (h : Rows T p) : CVZ.diag T = p := by
  funext i
  apply Complex.ofReal_injective
  rw [CVZ.diag_eq, h, ite_eq_left rfl]

theorem State.mass_eq (h : State T p q r) : mass T = 1 := by
  rw [mass,h.rows₁.diag_eq,h.first.total]

theorem State.support (h : State T p q r) {i j k} (hn : T i j k ≠ 0) :
    0 < p i ∧ 0 < q j ∧ 0 < r k := by
  rw [← h.rows₁.diag_eq, ← h.rows₂.diag_eq, ← h.rows₃.diag_eq]
  have ht : 0 < Complex.normSq (T i j k) :=
    lt_of_le_of_ne (Complex.normSq_nonneg _) (Ne.symm (mt Complex.normSq_eq_zero.mp hn))
  exact ⟨ht.trans_le (normSq_le_diag T i j k),ht.trans_le (normSq_le_diag (CVZ.cycle T) j k i),
    ht.trans_le (normSq_le_diag (CVZ.cycle (CVZ.cycle T)) k i j)⟩

theorem State.restore (h : State T p q r) (a b c : ℝ) :
    reach (dilate a b c p q r T) T := by
  refine ⟨fun i u => delta i u * (((p i)^(a/2) : ℝ) : ℂ)⁻¹,
    fun i u => delta i u * (((q i)^(b/2) : ℝ) : ℂ)⁻¹,
    fun i u => delta i u * (((r i)^(c/2) : ℝ) : ℂ)⁻¹, ?_⟩
  funext i j k
  simp only [localImage,delta,ite_mul,zero_mul,one_mul,Fintype.sum_ite_eq,dilate]
  by_cases hn : T i j k = 0
  · simp [hn]
  obtain ⟨hi,hj,hk⟩ := h.support hn
  have h₁ : ((p i ^ (a/2) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have h₂ : ((q j ^ (b/2) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have h₃ : ((r k ^ (c/2) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  field_simp

omit [Fintype I] [Fintype J] [Fintype K] in
theorem scaled_normSq (a b c : ℝ) (p : I → ℝ) (q : J → ℝ) (r : K → ℝ) (T : Triple I J K)
    {d : ℝ} (hd : 0 ≤ d) (i j k) (hp : 0 < p i) (hq : 0 < q j) (hr : 0 < r k) :
    Complex.normSq (((√d : ℂ) • dilate a b c p q r T) i j k) =
      d * (p i ^ a * (q j ^ b * (r k ^ c * Complex.normSq (T i j k)))) := by
  simp only [Pi.smul_apply,smul_eq_mul,dilate,map_mul,Complex.normSq_ofReal]
  rw [← sq,sq_sqrt hd,← rpow_add hp,add_halves,← rpow_add hq,add_halves,
    ← rpow_add hr,add_halves]

theorem local_mass {U : I → I → ℂ} {V : J → J → ℂ} {W : K → K → ℂ}
    (hu : Isometric U) (hv : Isometric V) (hw : Isometric W) (T : Triple I J K) :
    mass (localImage U V W T) = mass T := by
  let X' := cycle (move W (cycle (cycle T)))
  let X'' := cycle (cycle (move V (cycle X')))
  change mass (move U X'') = mass T
  simp only [X'', X',mass_cycle, move_mass _ hu, move_mass _ hv, move_mass _ hw]

theorem entropy_mass (h : State T p q r) (a b c : ℝ) (hd : 0 < d) :
    d ≤ mass ((√d : ℂ) • dilate a b c p q r T) * exp (score a b c p q r) := by
  let Z := (√d : ℂ) • dilate a b c p q r T
  let z := fun i : I × J × K => Complex.normSq (Z i.1 i.2.1 i.2.2)
  let w := fun i : I × J × K => Complex.normSq (T i.1 i.2.1 i.2.2)
  have hw : Prob w := by
    refine ⟨fun i => Complex.normSq_nonneg _, ?_⟩
    simpa [w,Fintype.sum_prod_type,mass,diag] using h.mass_eq
  have hpos (i : I × J × K) (hi : 0 < w i) :
      0 < z i ∧ log (z i) = log d + a*log (p i.1) + b*log (q i.2.1) +
        c*log (r i.2.2) + log (w i) := by
    obtain ⟨l,m,n⟩ := i
    have hn : T l m n ≠ 0 := by intro ht; simp [w,ht] at hi
    obtain ⟨hl,hm,hn'⟩ := h.support hn
    change 0 < Complex.normSq (T l m n) at hi
    simp only [z,w,Z,scaled_normSq a b c p q r T hd.le l m n hl hm hn']
    refine ⟨by positivity, ?_⟩
    rw [log_mul hd.ne' (by positivity), log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity),log_mul (by positivity) hi.ne',
      log_rpow hl, log_rpow hm, log_rpow hn']
    ring
  have hz : ∑ i, z i = mass Z := by simp [mass,diag,z,Fintype.sum_prod_type]
  have hz' : 0 < mass Z := by
    obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero (hw.total.trans_ne one_ne_zero)
    rw [← hz]
    exact (hpos i (lt_of_le_of_ne (hw.pos i) (Ne.symm hi))).1.trans_le
      (single_le_sum (f := z) (fun _ _ => Complex.normSq_nonneg _) (mem_univ i))
  have hg := ATG.A.gibbs hw.pos hw.total (fun i => show 0 ≤ z i from Complex.normSq_nonneg _)
    hz hz' (fun i hi => (hpos i hi).1)
  have hi (i) : w i * log (z i) = w i * log d + a*(w i * log (p i.1)) +
      b*(w i * log (q i.2.1)) + c*(w i * log (r i.2.2)) + w i * log (w i) := by
    rcases (hw.pos i).eq_or_lt with he|he
    · simp [← he]
    rw [(hpos i he).2]
    ring
  have h₁ : ∑ i, w i * log (p i.1) = -entropyNat p := by
    simp only [w,Fintype.sum_prod_type,← sum_mul,entropyNat,neg_neg]
    exact sum_congr rfl fun i _ => congrArg (· * _) (congrFun h.rows₁.diag_eq i)
  have h₂ : ∑ i, w i * log (q i.2.1) = -entropyNat q := by
    simp only [w,Fintype.sum_prod_type,entropyNat,neg_neg]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_comm]
    simp only [← sum_mul]
    exact congrArg (· * _) (congrFun h.rows₂.diag_eq j)
  have h₃ : ∑ i, w i * log (r i.2.2) = -entropyNat r := by
    simp only [w,Fintype.sum_prod_type,entropyNat,neg_neg]
    conv_lhs => arg 2; ext i; rw [sum_comm]
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    simp only [← sum_mul]
    exact congrArg (· * _) (congrFun h.rows₃.diag_eq k)
  simp only [hi, sum_add_distrib, ← mul_sum, ← sum_mul, hw.total,h₁,h₂,h₃,entropyNat] at hg
  change d ≤ mass Z * _
  apply (log_le_log_iff hd (mul_pos hz' (exp_pos _))).mp
  rw [log_mul hz'.ne' (exp_pos _).ne', log_exp]
  unfold score entropyNat
  linarith

end ATG.A.CVZ
