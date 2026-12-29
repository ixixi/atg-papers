module

public import ATG.Graphs.Conditional

/-! Matching with conditionally independent coordinates of different laws and alphabets. -/

@[expose] public section
noncomputable section
namespace ATG.Graphs

open ATG.A ATG.Types Filter Topology Real Finset Equiv
open scoped Classical

variable {T : Type} [Fintype T] {J : T → Type} [∀ t, Fintype (J t)]

theorem coordinate_expectation (c : ∀ t, J t → ℝ) (hc : ∀ t, c t ∈ laws (J t))
    (t : T) (g : J t → ℝ) :
    (∑ w : ∀ i, J i, (∏ i, c i (w i)) * g (w t)) = ∑ e, c t e * g e := by
  let v : ∀ i, J i → ℝ := fun i => if h : i = t then h.symm ▸ g else fun _ => 1
  let u : ∀ i, J i → ℝ := fun i e => c i e * v i e
  have he (w : ∀ i, J i) : (∏ i, c i (w i)) * g (w t) = ∏ i, u i (w i) := by
    simp only [u,prod_mul_distrib]
    have h : (∏ i, v i (w i)) = g (w t) := by
      rw [prod_eq_single t]
      · simp [v]
      · intro i _ hi
        simp [v,hi]
      simp
    rw [h]
  simp only [he]
  rw [← Fintype.prod_sum u,prod_eq_single t]
  · simp [u,v]
  · intro i _ hi
    simp [u,v,hi,(hc i).2]
  simp

theorem product_entropy (c : ∀ t, J t → ℝ) (hc : ∀ t, c t ∈ laws (J t)) :
    entropy (fun w : ∀ t, J t => ∏ i, c i (w i)) = ∑ i, entropy (c i) := by
  have he (w : ∀ t, J t) : (∏ i, c i (w i)) * log (∏ i, c i (w i)) =
      ∑ t, (∏ i, c i (w i)) * log (c t (w t)) := by
    rw [← mul_sum]
    by_cases hz : (∏ i, c i (w i)) = 0
    · rw [hz,zero_mul,zero_mul]
    exact congrArg (_ * ·) (log_prod (prod_ne_zero_iff.mp hz))
  simp only [entropy_eq,he]
  rw [sum_comm]
  have ht (t : T) := coordinate_expectation c hc t (fun e => log (c t e))
  simp only [ht,sum_neg_distrib]

variable [Nonempty T] {A I : Type} [Fintype A] [Fintype I] {p : A → ℝ} {f : Evaluation}

theorem tuple_disclosure (hf : LocalRules f) (hm : Multiplicative f) (x : A → I)
    (u : ∀ t, A → J t) (c : ∀ t, I → J t → ℝ)
    (hc : ∀ i t, c t i ∈ laws (J t))
    (hu : ∀ t, p ∈ channelLaws x (u t) (c t))
    (h : p ∈ channelLaws x (fun a t => u t a) (fun i w => ∏ t, c t i (w t))) :
    gain f x (fun a t => u t a) p ≤ ∑ t, gain f x (u t) p := by
  have he : entropy (marginal (pair x (fun a t => u t a)) p) - entropy (marginal x p) =
      ∑ t, (entropy (marginal (pair x (u t)) p) - entropy (marginal x p)) := by
    have ht (t) := entropy_channel_sum (hu t)
    have hv (i) := product_entropy (fun t => c t i) (hc i)
    rw [entropy_channel_sum h,add_sub_cancel_left]
    simp only [ht,add_sub_cancel_left,hv,mul_sum]
    rw [sum_comm]
  simp only [gain_formula,sum_sub_distrib,sum_add_distrib,← sum_div,sum_const,
    card_univ,nsmul_eq_mul] at *
  linarith only [he,type_match hf hm x u h.1]

theorem tuple_disclosure_right (hf : Both f) (x : A → I)
    (u : ∀ t, A → J t) (c : ∀ t, I → J t → ℝ)
    (hc : ∀ i t, c t i ∈ laws (J t)) (hu : ∀ t, p ∈ channelLaws x (u t) (c t))
    (h : p ∈ channelLaws x (fun a t => u t a) (fun i w => ∏ t, c t i (w t))) :
    gain f (fun a t => u t a) x p ≤ ∑ t, gain f (u t) x p := by
  simpa only [gain_reverse] using tuple_disclosure hf.2.1 hf.2.2 x u c hc hu h

end ATG.Graphs
