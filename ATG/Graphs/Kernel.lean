module

public import ATG.Graphs.Transport

/-! Conditional kernels and deterministic refinements. Kernels on null
fibres are completed by the uniform law. -/

@[expose] public section
noncomputable section
namespace ATG.Graphs

open ATG.A ATG.Types Filter Topology Real Finset Equiv
open scoped Classical

variable {A I J K : Type} [Fintype A] [Fintype I] [Fintype J] [Fintype K]
  {p : A → ℝ} {x : A → I} {y : A → J}

omit [Fintype J] [Fintype K] in
theorem joint_transform (p : A → ℝ) (x : A → I) (y : A → J) (b : I → K) (k : K) (j : J) :
    marginal (pair (b ∘ x) y) p (k,j) =
      ∑ i, if b i = k then marginal (pair x y) p (i,j) else 0 := by
  simp only [marginal,ite_sum_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [sum_eq_single (x a)]
  · simp [pair,ite_and]
  · intro i _ hi
    simp [pair,Ne.symm hi]
  · simp

omit [Fintype J] [Fintype K] in
theorem channel_transform {c : K → J → ℝ} (b : I → K)
    (h : p ∈ channelLaws x y (c ∘ b)) : p ∈ channelLaws (b ∘ x) y c := by
  refine ⟨h.1,fun k j => ?_⟩
  rw [joint_transform,push_twice]
  conv => rhs; lhs; unfold marginal
  rw [sum_mul]
  apply sum_congr rfl
  intro i _
  rw [h.2,Function.comp_apply]
  split <;> simp_all [marginal]

theorem channel_push {c : I → J → ℝ} (h : p ∈ channelLaws x y c) :
    marginal (pair x y) p ∈ channelLaws Prod.fst Prod.snd c := by
  refine ⟨marginal_mem _ h.1,fun i j => ?_⟩
  rw [← push_twice,← push_twice]
  exact h.2 i j

omit [Fintype K] in
theorem marginal_refine (p : A → ℝ) (x : A → I) (b : I → K) (k : K) (i : I) :
    marginal (pair (b ∘ x) x) p (k,i) = if b i = k then marginal x p i else 0 := by
  rw [joint_transform,sum_eq_single i]
  · simp [pair,marginal]
  · intro t _ ht
    have h : marginal (pair x x) p (t,i) = 0 := by
      apply sum_eq_zero
      intro a _
      simp [pair]
      grind
    simp [h]
  · simp

omit [Fintype K] in
theorem marginal_select (p : A → ℝ) (x : A → I) (b : I → K) (i : I) (k : K) :
    marginal (pair x (b ∘ x)) p (i,k) = if b i = k then marginal x p i else 0 := by
  have h : marginal (pair x (b ∘ x)) p (i,k) = marginal (pair (b ∘ x) x) p (k,i) := by
    simp [marginal,pair,and_comm]
  rw [h,marginal_refine]

theorem reverse_kernel (q : I → ℝ) (hq : q ∈ laws I) (b : I → K) :
    ∃ d : K → I → ℝ, (∀ k, d k ∈ laws I) ∧
      ∀ k i, marginal b q k * d k i = if b i = k then q i else 0 := by
  have : Nonempty I := laws_nonempty hq
  let d := fun k i => if marginal b q k = 0 then flat I i
    else (if b i = k then q i else 0) / marginal b q k
  refine ⟨d,fun k => ?_,fun k i => ?_⟩
  · by_cases h : marginal b q k = 0
    · simpa only [d,h,ite_true] using (flat_law (E:=I))
    have hv := (marginal_mem b hq).1 k
    refine ⟨fun i => ?_,?_⟩
    · simp only [d,ite_eq_right h]
      exact div_nonneg (by split <;> simp [hq.1 i]) hv
    simp only [d,ite_eq_right h,← sum_div]
    exact div_self h
  by_cases h : marginal b q k = 0
  · rw [h,zero_mul]
    split
    · next he =>
      have hv := le_marginal b hq i
      rw [he,h] at hv
      exact le_antisymm (hq.1 i) hv
    rfl
  simp only [d,ite_eq_right h,mul_div_cancel₀ _ h]



def decisionWeight (d : K → I → ℝ) (s : K → I) : ℝ := ∏ k, d k (s k)

theorem decision_law {d : K → I → ℝ} (hd : ∀ k, d k ∈ laws I) :
    decisionWeight d ∈ laws (K → I) := by
  refine ⟨fun s => prod_nonneg (fun i _ => (hd i).1 (s i)),?_⟩
  unfold decisionWeight
  rw [← Fintype.prod_sum d]
  simp [(show ∀ k, ∑ i, d k i = 1 from fun k => (hd k).2)]

theorem decision_marginal {d : K → I → ℝ} (hd : ∀ k, d k ∈ laws I) (k : K) (i : I) :
    (∑ s : K → I, if s k = i then decisionWeight d s else 0) = d k i := by
  let c := fun j a => if j = k then if a = i then d j a else 0 else d j a
  have ht (s : K → I) : (if s k = i then decisionWeight d s else 0) = ∏ j, c j (s j) := by
    by_cases he : s k = i
    · rw [ite_eq_left_iff.mpr (fun h => (h he).elim)]
      apply prod_congr rfl
      intro j _
      by_cases h : j = k
      · simp [c,h,he]
      simp [c,h]
    rw [ite_eq_right he]
    exact (prod_eq_zero (mem_univ k) (by simp [c,he])).symm
  simp_rw [ht]
  rw [← Fintype.prod_sum c,prod_eq_single k]
  · simp only [c,ite_true]
    rw [sum_eq_single i] <;> simp_all
  · intro j _ hj
    simp only [c,ite_eq_right hj]
    exact (hd j).2
  · simp

end ATG.Graphs
