module

public import ATG.B.Cycle
public import Mathlib.Data.Nat.PrimeFin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! A finite averaging argument for real sequences on odd primes. -/

@[expose] public section
noncomputable section

namespace ATG.B

open Finset Filter Real Topology

/-- Interpolation loss in bits at degree p−1. -/
def loss (p : ℕ) : ℝ := 6 * (log p / log 2) / (p-1 : ℝ)

theorem loss_zero : Tendsto loss atTop (𝓝 0) := by
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun n : ℕ => log n / (n:ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hcast
  have hinv : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hcast
  have h : Tendsto (fun n : ℕ => (6 / log 2) * (log n / (n:ℝ)) / (1 - (n:ℝ)⁻¹))
      atTop (𝓝 0) := by
    simpa only [zero_mul, mul_zero, zero_div, Pi.div_def, Pi.sub_def, Pi.mul_def] using
      ((tendsto_const_nhds (x := 6 / log 2)).mul hlog).div
        ((tendsto_const_nhds (x := (1:ℝ))).sub hinv) (by norm_num)
  apply h.congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn' : 1 < (n:ℝ) := by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ) := by linarith
  have hl : 0 < log 2 := log_pos (by norm_num)
  have h1 : 0 < (1 - (n:ℝ)⁻¹) := sub_pos.mpr (inv_lt_one_of_one_lt₀ hn')
  have h2 : 0 < (n:ℝ) - 1 := sub_pos.mpr hn'
  unfold loss
  field_simp

/-- Taking k large distinct primes costs nothing in the lower estimate.
The fixed overhead on the other side of the comparison is paid only once. -/
theorem prime_batch (N k : ℕ) :
    ∃ s : Finset ℕ, #s = k ∧ ∀ p ∈ s, p.Prime ∧ 3 ≤ p ∧ N < p := by
  obtain ⟨s, hs, hcard⟩ := (Nat.infinite_setOfPred_prime.sdiff
    (Set.finite_Iic (max N 2))).exists_subset_card_eq k
  refine ⟨s,hcard,?_⟩
  intro p hp
  have h := hs hp
  have h' : ¬ p ≤ max N 2 := h.2
  exact ⟨h.1, by omega, by omega⟩

/-- No limit or monotonicity hypothesis on either sequence is needed.
The finite sum comparison and the pointwise interpolation estimate are
hypotheses, not assertions about the price of any tensor. -/
theorem large_prime_excess (e d : ℕ → ℝ) {ε δ : ℝ}
    (hsum : ∀ s : Finset ℕ, s.Nonempty → (∀ p ∈ s, p.Prime ∧ 3 ≤ p) →
      ∑ p ∈ s, e p ≤ 3/2 + ∑ p ∈ s, d p)
    (hpoint : ∀ p : ℕ, p.Prime → 3 ≤ p → ε ≤ e p + loss p)
    (hδ : δ < ε) (N : ℕ) :
    ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ N < p ∧ δ < d p := by
  let a := (ε-δ)/2
  have ha : 0 < a := by unfold a; linarith
  obtain ⟨m, hm⟩ := eventually_atTop.1 (loss_zero.eventually (gt_mem_nhds ha))
  obtain ⟨k,hk⟩ := exists_nat_gt (3/2 / a)
  have hk' := (div_lt_iff₀ ha).mp hk
  have hpos : 0 < (k:ℝ) := lt_trans (by positivity) hk
  obtain ⟨s, hcard, hs⟩ := prime_batch (max N m) k
  have hne : s.Nonempty := card_pos.mp (hcard.symm ▸ (by exact_mod_cast hpos : 0 < k))
  have hbound := hsum s hne fun p hp => ⟨(hs p hp).1, (hs p hp).2.1⟩
  have he : ∑ _p ∈ s, (δ+a) ≤ ∑ p ∈ s, e p := by
    refine sum_le_sum ?_
    intro p hp
    obtain ⟨hp', hp3, hpm⟩ := hs p hp
    have hlt : loss p < a := hm p (by omega)
    unfold a at *
    linarith [hpoint p hp' hp3]
  have hd : ∑ _p ∈ s, δ < ∑ p ∈ s, d p := by
    rw [sum_const, hcard, nsmul_eq_mul] at he ⊢
    linarith
  obtain ⟨p,hp,hgt⟩ := exists_lt_of_sum_lt hd
  exact ⟨p, (hs p hp).1, (hs p hp).2.1, lt_of_le_of_lt (le_max_left _ _) (hs p hp).2.2, hgt⟩

/-- Application to sequences of functions of two words. The scalar comparison
assumptions refer to the functions on cycle laws, not on path powers. -/
theorem positive_path_powers (e d : ℕ → ℝ) {ε : ℝ} (hε : 0 < ε)
    (hsum : ∀ s : Finset ℕ, s.Nonempty → (∀ p ∈ s, p.Prime ∧ 3 ≤ p) →
      ∑ p ∈ s, e p ≤ 3/2 + ∑ p ∈ s, d p)
    (hpoint : ∀ p : ℕ, p.Prime → 3 ≤ p → ε ≤ e p + loss p)
    (F : ∀ n, (Cycle.Word n × Cycle.Word n → ℝ) → ℝ)
    (hF : ∀ n w, w ∈ Types.laws (Cycle.Word n × Cycle.Word n) → 0 ≤ F n w)
    (hl : ∀ n, Types.MarginalConcave Prod.fst (F n))
    (hr : ∀ n, Types.MarginalConcave Prod.snd (F n))
    (hd : ∀ p : ℕ, ∀ [NeZero p], p.Prime → 3 ≤ p → d p = F p (Cycle.uniform p))
    (N : ℕ) :
    ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ N < p ∧
      0 < F p (Cycle.iid p (gold 0) (gold 1) (gold 2)) := by
  obtain ⟨p,hp,hp3,hN,hpos⟩ := large_prime_excess e d hsum hpoint hε N
  let _ : NeZero p := ⟨hp.ne_zero⟩
  rw [hd p hp hp3] at hpos
  have ht := Cycle.gold_transfer hp3 (hF p) (hl p) (hr p)
  have hs := Cycle.success_pos hp3 (gold_pos 0) (gold_pos 1) (gold_pos 2)
  rw [Cycle.gold_success hp3] at hs
  exact ⟨p,hp,hp3,hN,(mul_pos hs hpos).trans_le ht⟩

end ATG.B
