module

public import ATG.Graphs.Words

/-! A uniform finite bound for the logarithm of an exact type class. -/

@[expose] public section
noncomputable section
namespace ATG.Graphs

open ATG.Types Finset Real
open scoped Classical

def factorialError (n : ℕ) : ℝ := log n.factorial - n * log n + n

theorem factorial_error (n : ℕ) : 0 ≤ factorialError n ∧ factorialError n ≤ 1 + log n := by
  induction n with
  | zero => simp [factorialError]
  | succ n ih =>
    rcases eq_or_ne n 0 with rfl|hn
    · simp [factorialError]
    have hp : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have h₁ := mul_le_mul_of_nonneg_left
      (log_le_sub_one_of_pos (show 0 < ((n:ℝ)+1) / n by positivity)) hp.le
    have h₂ := mul_le_mul_of_nonneg_left
      (log_le_sub_one_of_pos (show 0 < (n:ℝ) / (n+1) by positivity))
      (show 0 ≤ (n:ℝ)+1 by positivity)
    rw [log_div (by positivity) hp.ne',mul_sub,mul_sub,mul_div_cancel₀ _ hp.ne'] at h₁
    rw [log_div hp.ne' (by positivity),mul_sub,mul_sub,mul_div_cancel₀ _ (by positivity)] at h₂
    unfold factorialError at *
    rw [Nat.factorial_succ]
    push_cast
    have hf := Nat.factorial_pos n
    rw [log_mul (by positivity) (by positivity)]
    constructor <;> linarith

variable {D I : Type} [Fintype D] [Nonempty D] [Fintype I]

theorem entropy_counts (x : D → I) :
    (Fintype.card D : ℝ) * entropy (empirical x) =
      Fintype.card D * log (Fintype.card D) - ∑ i, tally x i * log (tally x i) := by
  let N : ℝ := Fintype.card D
  have hN : 0 < N := by unfold N; exact_mod_cast Fintype.card_pos
  have h (i : I) : N * (empirical x i * log (empirical x i)) =
      tally x i * log (tally x i) - tally x i * log N := by
    change N * (tally x i / N * log (tally x i / N)) = _
    by_cases ht : tally x i = 0
    · simp [ht]
    rw [log_div (by exact_mod_cast ht) hN.ne', ← mul_assoc,mul_div_cancel₀ _ hN.ne',mul_sub]
  rw [entropy_eq,mul_neg,mul_sum]
  change -(∑ i, N * (empirical x i * log (empirical x i))) = _
  simp only [h,sum_sub_distrib,← sum_mul,←Nat.cast_sum,tally_sum,N]
  ring

theorem extent_error [DecidableEq D] (x : D → I) :
    extent (permWord x) - Fintype.card D * entropy (empirical x) =
      factorialError (Fintype.card D) - ∑ i, factorialError (tally x i) := by
  have h := congrArg (fun n : ℕ => log n) (perm_volume x)
  have hv := volume_pos (permWord x)
  have hh (i : I) : (0:ℝ) < (tally x i).factorial := by exact_mod_cast Nat.factorial_pos _
  push_cast at h
  rw [log_mul (by positivity) (prod_pos fun i _ => hh i).ne',log_prod (fun i _ => (hh i).ne')] at h
  rw [entropy_counts]
  simp only [extent,factorialError,sum_add_distrib,sum_sub_distrib,← Nat.cast_sum,tally_sum]
  linarith

theorem extent_close [DecidableEq D] (x : D → I) :
    |extent (permWord x) - Fintype.card D * entropy (empirical x)| ≤
      (Fintype.card I + (1:ℝ)) * (1 + log (Fintype.card D)) := by
  rw [extent_error]
  have hN : (1:ℝ) ≤ Fintype.card D := by exact_mod_cast Fintype.card_pos
  have hlog := log_nonneg hN
  have h (i : I) : 0 ≤ factorialError (tally x i) ∧
      factorialError (tally x i) ≤ 1 + log (Fintype.card D) := by
    obtain ⟨h₁,h₂⟩ := factorial_error (tally x i)
    refine ⟨h₁,h₂.trans (add_le_add le_rfl ?_)⟩
    by_cases ht : tally x i = 0
    · simpa [ht] using hlog
    apply log_le_log (by positivity)
    exact_mod_cast Fintype.card_subtype_le _
  have hs := sum_le_sum (s := univ) (fun i _ => (h i).2)
  rw [sum_const,card_univ,nsmul_eq_mul] at hs
  have ht := sum_nonneg (s := univ) (fun i _ => (h i).1)
  rw [abs_le]
  constructor <;> nlinarith [factorial_error (Fintype.card D)]

end ATG.Graphs
