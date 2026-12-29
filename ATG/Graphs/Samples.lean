module

public import ATG.Graphs.Tests

/-! Positive empirical approximations retaining exact ties among atoms. -/

@[expose] public section
noncomputable section
namespace ATG.Graphs

open ATG.A ATG.Types Filter Topology Real Finset Equiv
open scoped Classical

variable {D E I J : Type} [Fintype D] [Fintype E]

theorem push_twice (x : D → E) (l : E → I) (p : D → ℝ) :
    marginal (l ∘ x) p = marginal l (marginal x p) := by
  funext i
  unfold marginal
  simp only [ite_sum_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  rw [sum_eq_single (x d)]
  · simp
  · intro i _ hi
    simp [Ne.symm hi]
  · simp

def samples (n : ℕ) (w : ℝ) : ℕ := ⌊(n:ℝ) * w⌋₊ + 1

theorem samples_tendsto {w : ℝ} (hw : 0 ≤ w) :
    Tendsto (fun n : ℕ => (samples n w : ℝ) / n) atTop (𝓝 w) := by
  have hi : Tendsto (fun n : ℕ => 1 / (n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have ht := (tendsto_const_nhds (x:=w)).add hi
  rw [add_zero] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    rw [le_div_iff₀ (by positivity),mul_comm]
    simpa [samples] using (Nat.lt_floor_add_one ((n:ℝ) * w)).le
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hn' : 0 < (n:ℝ) := by positivity
  rw [div_le_iff₀ hn',add_mul,div_mul_cancel₀ _ hn'.ne',mul_comm]
  simp [samples, Nat.floor_le (show 0 ≤ (n:ℝ)*w by positivity)]

abbrev Sample (n : ℕ) (p : E → ℝ) := Σ e, Fin (samples n (p e))

omit [Fintype E] in
theorem sample_nonempty [Nonempty E] (n : ℕ) (p : E → ℝ) : Nonempty (Sample n p) :=
  ⟨⟨Classical.arbitrary E,⟨0,Nat.succ_pos _⟩⟩⟩

theorem sample_tally (n : ℕ) (p : E → ℝ) (e : E) :
    tally (Sigma.fst : Sample n p → E) e = samples n (p e) := by
  let u : Fin (samples n (p e)) ≃ {d : Sample n p // d.fst = e} :=
    { toFun := fun i => ⟨⟨e,i⟩,rfl⟩
      invFun := fun d => Fin.cast (congrArg (fun a => samples n (p a)) d.property) d.val.2
      left_inv := fun i => rfl
      right_inv := by rintro ⟨⟨e,i⟩,rfl⟩; rfl }
  exact (Fintype.card_congr u.symm).trans (Fintype.card_fin _)

theorem sample_limit {p : E → ℝ} (hp : p ∈ laws E) :
    Tendsto (fun n => empirical (Sigma.fst : Sample n p → E)) atTop (𝓝 p) := by
  have hs := tendsto_finsetSum univ fun e _ => samples_tendsto (hp.1 e)
  rw [hp.2] at hs
  rw [tendsto_pi_nhds]
  intro e
  have h := (samples_tendsto (hp.1 e)).div hs one_ne_zero
  rw [div_one] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  rw [Pi.div_apply,← sum_div,div_div_div_cancel_right₀ (by positivity),empirical,sample_tally,
    Fintype.card_sigma]
  simp

variable [Fintype I] [Fintype J]

theorem premium_observation [DecidableEq D] (f : Evaluation) {l : E → I} {r : E → J}
    (hi : Function.Injective (pair l r)) (w : D → E) :
    premium f (l ∘ w) (r ∘ w) = empiricalFee f (l ∘ w) (r ∘ w) - score l r (empirical w) := by
  have h : pair (l ∘ w) (r ∘ w) = pair l r ∘ w := rfl
  rw [premium,h,empirical_marginal,empirical_marginal,empirical_marginal,empirical_marginal,
    push_twice,push_twice,push_twice,entropy_injection _ _ hi,score]
  ring

theorem score_le_fee [Nonempty E] {f : Evaluation} (hf : Both f)
    {l : E → I} {r : E → J} (hi : Function.Injective (pair l r))
    {p : E → ℝ} (hp : p ∈ laws E) : score l r p ≤ fee f l r := by
  apply le_of_tendsto ((continuous_score l r).continuousAt.tendsto.comp (sample_limit hp))
  filter_upwards with n
  have : Nonempty (Sample n p) := sample_nonempty _ _
  let w := (Sigma.fst : Sample n p → E)
  have h := premium_nonneg hf (l ∘ w) (r ∘ w)
  rw [premium_observation f hi] at h
  exact (sub_nonneg.mp h).trans (empiricalFee_le hf.1.1 hf.1.2 _ _ _)

end ATG.Graphs
