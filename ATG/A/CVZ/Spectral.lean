module

public import ATG.A.CVZ.Duality

/-! Spectral laws for the singleton variational formula. -/

@[expose] public section
noncomputable section
namespace ATG.A.CVZ
open Finset Real
open scoped Classical

variable {I J K A B C : Type} [Fintype I] [Fintype J] [Fintype K]
  [Fintype A] [Fintype B] [Fintype C]
  {X : Triple I J K} {Y : Triple A B C}
  {p : I → ℝ} {q : J → ℝ} {r : K → ℝ} {s : A → ℝ} {t : B → ℝ} {u : C → ℝ}
  {x y b L M : ℝ}

theorem Cover.product (h : Cover X x y b L p q r) (h' : Cover Y x y b M s t u) :
    Cover (grouped X Y) x y b (L+M) (independent p s) (independent q t) (independent r u) := by
  refine ⟨h.first.independent h'.first,h.second.independent h'.second,
    h.third.independent h'.third,?_⟩
  rintro ⟨i,l⟩ ⟨j,m⟩ ⟨k,n⟩ hn
  obtain ⟨hi,hj,hk,hx⟩ := h.bound i j k (mul_ne_zero_iff.mp hn).1
  obtain ⟨hl,hm,hn',hy⟩ := h'.bound l m n (mul_ne_zero_iff.mp hn).2
  simp only [independent, log_mul hi.ne' hl.ne',log_mul hj.ne' hm.ne',log_mul hk.ne' hn'.ne']
  exact ⟨mul_pos hi hl,mul_pos hj hm,mul_pos hk hn',by linarith⟩

theorem Cover.direct (hw : x+y+b=1) (hL : 0 < L) (hM : 0 < M)
    (h : Cover X x y b (log L) p q r) (h' : Cover Y x y b (log M) s t u) :
    Cover (blockSum X Y) x y b (log (L+M)) (mixture (L/(L+M)) (M/(L+M)) p s)
      (mixture (L/(L+M)) (M/(L+M)) q t) (mixture (L/(L+M)) (M/(L+M)) r u) := by
  have hl : 0 < L/(L+M) := by positivity
  have hm : 0 < M/(L+M) := by positivity
  have he : L/(L+M) + M/(L+M) = 1 := by rw [← add_div,div_self (by positivity)]
  refine ⟨Prob.mixture hl.le hm.le he h.first h'.first,
    Prob.mixture hl.le hm.le he h.second h'.second,
    Prob.mixture hl.le hm.le he h.third h'.third, ?_⟩
  rintro (i|i) (j|j) (k|k) hn <;> simp only [blockSum,ne_eq,not_true_eq_false] at hn
  · obtain ⟨hi,hj,hk,hh⟩ := h.bound i j k hn
    refine ⟨mul_pos hl hi,mul_pos hl hj,mul_pos hl hk,?_⟩
    simp only [mixture,log_mul hl.ne' hi.ne',log_mul hl.ne' hj.ne',log_mul hl.ne' hk.ne',
      log_div hL.ne' (show L+M ≠ 0 by positivity)]
    linarith only [hh,congrArg (fun t => t * (log L - log (L+M))) hw]
  · obtain ⟨hi,hj,hk,hh⟩ := h'.bound i j k hn
    refine ⟨mul_pos hm hi,mul_pos hm hj,mul_pos hm hk,?_⟩
    simp only [mixture,log_mul hm.ne' hi.ne',log_mul hm.ne' hj.ne',log_mul hm.ne' hk.ne',
      log_div hM.ne' (show L+M ≠ 0 by positivity)]
    linarith only [hh,congrArg (fun t => t * (log M - log (L+M))) hw]

theorem quantum_multiplicative (hx : 0 ≤ x) (hy : 0 ≤ y) (hb : 0 ≤ b) :
    Multiplicative (quantum x y b) := by
  intro I J K A B C _ _ _ _ _ _ X Y
  dsimp only
  by_cases hX : X = 0
  · rw [hX,show grouped (0 : Triple I J K) Y = 0 by funext i j k; simp [grouped],
      quantum_zero, quantum_zero, zero_mul]
  by_cases hY : Y = 0
  · rw [hY,show grouped X (0 : Triple A B C) = 0 by funext i j k; simp [grouped],
      quantum_zero, quantum_zero, mul_zero]
  obtain ⟨X',p,q,r,hr,h⟩ := duality hx hy hb hX
  obtain ⟨Y',s,t,u,hr',h'⟩ := duality hx hy hb hY
  have hu := (quantum_mono hx hy hb (hr.product hr')).trans ((h.product h').quantum_le hx hy hb)
  rw [exp_add,exp_log (quantum_pos hx hy hb hX),exp_log (quantum_pos hx hy hb hY)] at hu
  exact le_antisymm hu (quantum_product_le hx hy hb X Y)

omit [Fintype I] [Fintype J] [Fintype K] in
theorem reach_zero_left (Y : Triple A B C) : reach Y (blockSum (0 : Triple I J K) Y) := by
  refine ⟨Sum.elim (fun _ => 0) delta,Sum.elim (fun _ => 0) delta,
    Sum.elim (fun _ => 0) delta,?_⟩
  funext i j k
  rcases i with i|i <;> rcases j with j|j <;> rcases k with k|k <;>
    simp [blockSum,localImage,delta,ite_mul]

omit [Fintype A] [Fintype B] [Fintype C] in
theorem reach_zero_right (X : Triple I J K) : reach X (blockSum X (0 : Triple A B C)) := by
  refine ⟨Sum.elim delta (fun _ => 0),Sum.elim delta (fun _ => 0),
    Sum.elim delta (fun _ => 0),?_⟩
  funext i j k
  rcases i with i|i <;> rcases j with j|j <;> rcases k with k|k <;>
    simp [blockSum,localImage,delta,ite_mul]

theorem quantum_additive (hx : 0 ≤ x) (hy : 0 ≤ y) (hb : 0 ≤ b) (hw : x+y+b=1) :
    AdditiveBlocks (quantum x y b) := by
  intro I J K A B C _ _ _ _ _ _ X Y
  apply le_antisymm _ (quantum_sum_le hx hy hb hw X Y)
  by_cases hX : X = 0
  · rw [hX,quantum_zero,zero_add]
    exact quantum_mono hx hy hb (reach_zero_left _)
  by_cases hY : Y = 0
  · rw [hY,quantum_zero,add_zero]
    exact quantum_mono hx hy hb (reach_zero_right _)
  obtain ⟨X',p,q,r,hr,h⟩ := duality hx hy hb hX
  obtain ⟨Y',s,t,u,hr',h'⟩ := duality hx hy hb hY
  have hL := quantum_pos hx hy hb hX
  have hM := quantum_pos hx hy hb hY
  have hu := (quantum_mono hx hy hb (hr.direct hr')).trans
    ((Cover.direct hw hL hM h h').quantum_le hx hy hb)
  rwa [exp_log (add_pos hL hM)] at hu

theorem equal_weight_bound : DimensionBound (quantum (1/3) (1/3) (1/3)) := by
  intro I J K _ _ _ X
  dsimp only
  by_cases hn : X = 0
  · rw [hn,quantum_zero]
    positivity
  obtain ⟨hi,hj,hk⟩ := nonempty_of_ne hn
  rw [mul_rpow (by positivity) (by positivity),mul_rpow (by positivity) (by positivity)]
  exact quantum_dimension (by norm_num) (by norm_num) (by norm_num) X

theorem equal_weight_data : QuantumData (quantum (1/3) (1/3) (1/3)) := by
  have hx : 0 ≤ (1/3 : ℝ) := by norm_num
  refine ⟨quantum_monotone hx hx hx, quantum_additive hx hx hx (by norm_num),
    quantum_multiplicative hx hx hx,equal_weight_bound,?_,?_⟩
  · intro I J K _ _ _
    exact quantum_zero _ _ _
  · intro I J K _ _ _ _ _ _ _ _ _ X hm
    dsimp only
    rw [quantum_mixed hx hx hx hm,mul_rpow (by positivity) (by positivity),
      mul_rpow (by positivity) (by positivity)]

end ATG.A.CVZ
