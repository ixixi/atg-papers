module

public import ATG.Graphs.Positive

/-! The common-coordinate inequality for observations that are
conditionally independent given the common coordinate. -/

@[expose] public section
noncomputable section
namespace ATG.Graphs

open ATG.A ATG.Types Filter Topology Real Finset Equiv
open scoped Classical

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J] {f : Evaluation}
  {p : A → ℝ} {x : A → I} {y : A → J} {c : I → J → ℝ}

theorem entropy_channel_sum (hp : p ∈ channelLaws x y c) :
    entropy (marginal (pair x y) p) = entropy (marginal x p) +
      ∑ i, marginal x p i * entropy (c i) := by
  rw [entropy_channel hp]
  have h := sum_marginal_mul (pair x y) p (fun ij => log (c ij.1 ij.2))
  rw [Fintype.sum_prod_type] at h
  simp only [hp.2,mul_assoc,← mul_sum,pair] at h
  rw [← h]
  simp only [entropy_eq,mul_neg,sum_neg_distrib,sub_eq_add_neg]

variable {T : Type} [Fintype T] [Nonempty T]

theorem gain_match (hf : LocalRules f) (hm : Multiplicative f)
    (x : A → I) (u : T → A → J) (hp : p ∈ laws A)
    (h : entropy (marginal (pair x (fun a i => u i a)) p) - entropy (marginal x p) =
      ∑ i, (entropy (marginal (pair x (u i)) p) - entropy (marginal x p))) :
    gain f x (fun a i => u i a) p ≤ ∑ i, gain f x (u i) p := by
  simp only [gain_formula,sum_sub_distrib,sum_add_distrib,← sum_div,sum_const,
    card_univ,nsmul_eq_mul] at *
  have hs := type_match hf hm x u hp
  linarith only [h,hs]

theorem channel_match (hf : LocalRules f) (hm : Multiplicative f)
    (x : A → I) (u : T → A → J) (hc : ∀ i, c i ∈ laws J)
    (h : p ∈ channelLaws x (fun a i => u i a) (independent T ∘ c))
    (hu : ∀ i, p ∈ channelLaws x (u i) c) :
    gain f x (fun a i => u i a) p ≤ ∑ i, gain f x (u i) p := by
  apply gain_match hf hm x u h.1
  rw [entropy_channel_sum h,add_sub_cancel_left]
  have ht (i) := entropy_channel_sum (hu i)
  simp only [ht,add_sub_cancel_left,sum_const,card_univ,nsmul_eq_mul,Function.comp_apply,
    independent_entropy T (hc _)]
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  ring

omit [Fintype I] [Fintype J] in
theorem marginal_id (p : A → ℝ) : marginal id p = p := by
  funext a
  rw [marginal,sum_eq_single a]
  · simp
  · intro i _ hi
    simp [hi]
  · simp


omit [Fintype I] [Fintype J] in
def jointLaw (q : I → ℝ) (c : I → J → ℝ) (a : I × J) := q a.1 * c a.1 a.2

theorem joint_law {q : I → ℝ} (hq : q ∈ laws I) (hc : ∀ i, c i ∈ laws J) :
    jointLaw q c ∈ laws (I × J) := by
  refine ⟨fun a => mul_nonneg (hq.1 _) ((hc _).1 _),?_⟩
  simp [Fintype.sum_prod_type,jointLaw,← mul_sum,
    (show ∀ i, ∑ j, c i j = 1 from fun i => (hc i).2),hq.2]

theorem joint_fst (q : I → ℝ) (hc : ∀ i, c i ∈ laws J) :
    marginal Prod.fst (jointLaw q c) = q := by
  funext i
  rw [marginal,Fintype.sum_prod_type,sum_eq_single i]
  · simp [jointLaw,← mul_sum,(hc i).2]
  · intro j _ h
    simp [h]
  · simp

theorem joint_channel {q : I → ℝ} (hq : q ∈ laws I) (hc : ∀ i, c i ∈ laws J) :
    jointLaw q c ∈ channelLaws Prod.fst Prod.snd c := by
  refine ⟨joint_law hq hc,fun i j => ?_⟩
  rw [show pair (Prod.fst (α:=I) (β:=J)) Prod.snd = id from rfl,
    marginal_id,joint_fst q hc]
  rfl

omit [Nonempty T] in
theorem joint_coordinates {q : I → ℝ} (hq : q ∈ laws I) (hc : ∀ i, c i ∈ laws J)
    (a : T) :
    jointLaw q (independent T ∘ c) ∈
      channelLaws Prod.fst (fun e : I × (T → J) => e.2 a) c := by
  have hu (i) : (independent T ∘ c) i ∈ laws (T → J) := independent_law T (hc i)
  refine ⟨joint_law hq hu,fun i j => ?_⟩
  rw [joint_fst q hu,marginal,Fintype.sum_prod_type,sum_eq_single i]
  · have he := independent_term T (hc i) a (fun v => if v = j then 1 else 0)
    rw [sum_eq_single j] at he
    · simp only [mul_ite,mul_one,mul_zero,ite_true] at he
      simpa [pair,jointLaw,mul_ite,mul_sum] using congrArg (q i * ·) he
    · intro k _ h
      simp [h]
    · simp
  · intro k _ h
    simp [pair,h]
  · simp

theorem split_match (hf : LocalRules f) (hm : Multiplicative f)
    {q : I → ℝ} (hq : q ∈ laws I) (hc : ∀ i, c i ∈ laws J) :
    gain f Prod.fst Prod.snd (jointLaw q (independent T ∘ c)) ≤
      Fintype.card T * gain f Prod.fst Prod.snd (jointLaw q c) := by
  have h := channel_match hf hm Prod.fst (fun (i:T) (e : I × (T → J)) => e.2 i)
    hc (joint_channel hq (fun i => independent_law T (hc i))) (joint_coordinates hq hc)
  apply h.trans_eq
  rw [← nsmul_eq_mul,← card_univ,← sum_const]
  apply sum_congr rfl
  intro i _
  have ht := joint_coordinates hq hc i
  have he : marginal (pair Prod.fst (fun e : I × (T → J) => e.2 i)) (jointLaw q (independent T ∘ c)) =
      jointLaw q c := by
    funext ⟨a,b⟩
    rw [ht.2,joint_fst (c:=independent T ∘ c) q (fun j => independent_law T (hc j))]
    rfl
  conv => rhs; rw [← he]
  exact (gain_push hf hm Prod.fst Prod.snd (pair Prod.fst (fun e : I × (T → J) => e.2 i)) ht.1).symm

end ATG.Graphs
