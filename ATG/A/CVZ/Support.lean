module

public import ATG.A.CVZ.Diagonals
public import ATG.A.CVZ.Samples

/-! Supporting logarithmic weights give an upper bound on the quantum value. -/

@[expose] public section
noncomputable section
namespace ATG.A.CVZ
open Finset Real
open scoped Classical

variable {I J K A B C : Type} [Fintype I] [Fintype J] [Fintype K]
  [Fintype A] [Fintype B] [Fintype C]
  {X : Triple I J K} {p : I → ℝ} {q : J → ℝ} {r : K → ℝ}
  {x y b L v : ℝ}

structure Cover (X : Triple I J K) (x y b L : ℝ) (p : I → ℝ) (q : J → ℝ)
    (r : K → ℝ) : Prop where
  first : Prob p
  second : Prob q
  third : Prob r
  bound : ∀ i j k, X i j k ≠ 0 →
    0 < p i ∧ 0 < q j ∧ 0 < r k ∧
      -(x*log (p i) + y*log (q j) + b*log (r k)) ≤ L

theorem Cover.rotate (h : Cover X x y b L p q r) :
    Cover (CVZ.cycle X) y b x L q r p := by
  refine ⟨h.second,h.third,h.first,?_⟩
  intro j k i hn
  obtain ⟨hp,hq,hr,hh⟩ := h.bound i j k hn
  exact ⟨hq,hr,hp,by linarith⟩

theorem Cover.map (h : Cover X x y b L p q r)
    (a : A → I → ℂ) (d : B → J → ℂ) (c : C → K → ℂ)
    {s : A → ℝ} {t : B → ℝ} {u : C → ℝ}
    (hs : Prob s) (ht : Prob t) (hu : Prob u)
    (ha : ∀ i j, a i j ≠ 0 → p j ≤ s i)
    (hd : ∀ i j, d i j ≠ 0 → q j ≤ t i)
    (hc : ∀ i j, c i j ≠ 0 → r j ≤ u i)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hb : 0 ≤ b) :
    Cover (localImage a d c X) x y b L s t u := by
  refine ⟨hs,ht,hu,?_⟩
  intro i j k hn
  obtain ⟨l,_,hl⟩ := exists_ne_zero_of_sum_ne_zero hn
  obtain ⟨hal,hl⟩ := mul_ne_zero_iff.mp hl
  obtain ⟨m,_,hm⟩ := exists_ne_zero_of_sum_ne_zero hl
  obtain ⟨hdm,hm⟩ := mul_ne_zero_iff.mp hm
  obtain ⟨n,_,hn⟩ := exists_ne_zero_of_sum_ne_zero hm
  obtain ⟨hcn,hn⟩ := mul_ne_zero_iff.mp hn
  obtain ⟨hp,hq,hr,hL⟩ := h.bound l m n hn
  have hi := ha _ _ hal
  have hj := hd _ _ hdm
  have hk := hc _ _ hcn
  exact ⟨hp.trans_le hi,hq.trans_le hj,hr.trans_le hk,
    (neg_le_neg (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left (log_le_log hp hi) hx)
      (mul_le_mul_of_nonneg_left (log_le_log hq hj) hy))
      (mul_le_mul_of_nonneg_left (log_le_log hr hk) hb))).trans hL⟩

theorem Cover.gibbs (h : Cover X x y b L p q r) (hp : Prob (diag X)) :
    entropyNat (diag X) + ∑ i, diag X i * log (p i) ≤ 0 := by
  rw [← log_one]
  exact ATG.A.gibbs hp.pos hp.total h.first.pos h.first.total zero_lt_one (by
    intro i hi
    obtain ⟨j,_,hj⟩ := exists_ne_zero_of_sum_ne_zero hi.ne'
    obtain ⟨k,_,hk⟩ := exists_ne_zero_of_sum_ne_zero hj
    exact (h.bound i j k (by intro hz; simp [hz] at hk)).1)

theorem Cover.score_le (h : Cover X x y b L p q r) (hp : Prob (diag X))
    (hq : Prob (diag (cycle X))) (hr : Prob (diag (cycle (cycle X))))
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hb : 0 ≤ b) :
    score x y b (diag X) (diag (cycle X)) (diag (cycle (cycle X))) ≤ L := by
  have hm : -(x * ∑ i, diag X i * log (p i) +
      y * ∑ j, diag (cycle X) j * log (q j) +
      b * ∑ k, diag (cycle (cycle X)) k * log (r k)) ≤ L := by
    have hu (i j k) : -(x * (Complex.normSq (X i j k) * log (p i)) +
        y * (Complex.normSq (X i j k) * log (q j)) +
        b * (Complex.normSq (X i j k) * log (r k))) ≤ Complex.normSq (X i j k) * L := by
      by_cases hn : X i j k = 0
      · simp [hn]
      linarith only [mul_le_mul_of_nonneg_left (h.bound i j k hn).2.2.2 (Complex.normSq_nonneg (X i j k))]
    calc
      _ ≤ (∑ i, diag X i) * L := by
        simp only [diag, CVZ.cycle, sum_mul, mul_sum]
        conv_lhs =>
          arg 1
          arg 1
          arg 2
          arg 2; ext j
          rw [sum_comm]
        conv_lhs =>
          arg 1
          arg 1
          arg 2
          rw [sum_comm]
        conv_lhs =>
          arg 1
          arg 2
          rw [sum_comm]
          arg 2; ext i
          rw [sum_comm]
        rw [← sum_add_distrib, ← sum_add_distrib, ← sum_neg_distrib]
        refine sum_le_sum fun i _ => ?_
        rw [← sum_add_distrib, ← sum_add_distrib, ← sum_neg_distrib]
        refine sum_le_sum fun j _ => ?_
        rw [← sum_add_distrib, ← sum_add_distrib, ← sum_neg_distrib]
        exact sum_le_sum fun k _ => hu _ _ _
      _ = _ := by rw [hp.total,one_mul]
  unfold score
  linarith only [hm,mul_le_mul_of_nonneg_left (h.gibbs hp) hx,
    mul_le_mul_of_nonneg_left (h.rotate.gibbs hq) hy,
    mul_le_mul_of_nonneg_left (h.rotate.rotate.gibbs hr) hb]

theorem Cover.sample_le (h : Cover X x y b L p q r)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hb : 0 ≤ b) (hv : v ∈ samples x y b X) : v ≤ exp L := by
  rcases hv with rfl | ⟨A,B,C,ha,hb',hc,T,s,t,u,⟨a,d,c,rfl⟩,hs,rfl⟩
  · exact (exp_pos _).le
  obtain ⟨U,hu,hu',hu''⟩ := weighted_qr p a
  obtain ⟨V,hv,hv',hv''⟩ := weighted_qr q d
  obtain ⟨W,hw,hw',hw''⟩ := weighted_qr r c
  let T := localImage a d c X
  let Z := localImage U V W T
  have hz : Cover Z x y b L (extend p) (extend q) (extend r) := by
    unfold Z T
    rw [local_comp]
    exact h.map (compose U a) (compose V d) (compose W c) h.first.extend h.second.extend
      h.third.extend hu'' hv'' hw'' hx hy hb
  have ez : diag Z = push U s := diag_local hs.rows₁ U hv hw
  have ez' : diag (cycle Z) = push V t := by
    unfold Z
    rw [local_cycle]
    exact diag_local hs.rows₂ V hw hu
  have ez'' : diag (cycle (cycle Z)) = push W u := by
    unfold Z
    rw [local_cycle,local_cycle]
    exact diag_local hs.rows₃ W hu hv
  have hh := hz.score_le (ez.symm ▸ hs.first.push hu) (ez'.symm ▸ hs.second.push hv)
    (ez''.symm ▸ hs.third.push hw) hx hy hb
  rw [ez,ez',ez''] at hh
  exact exp_le_exp.mpr ((add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (push_entropy hs.first hu hu') hx)
    (mul_le_mul_of_nonneg_left (push_entropy hs.second hv hv') hy))
    (mul_le_mul_of_nonneg_left (push_entropy hs.third hw hw') hb)).trans hh)

theorem Cover.quantum_le (h : Cover X x y b L p q r)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hb : 0 ≤ b) : quantum x y b X ≤ exp L :=
  csSup_le ⟨_,sample_zero _ _ _ _⟩ fun _ hv => h.sample_le hx hy hb hv

end ATG.A.CVZ
