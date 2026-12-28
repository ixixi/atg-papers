module

public import ATG.B.Cycle
public import ATG.B.Value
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

open scoped Classical

/-- Extend the positive part of the difference by zero off the index set. -/
def deficit (P : ℕ → Prop) (e d : ℕ → ℝ) (i : ℕ) : ℝ :=
  if P i then max (e i - d i) 0 else 0

theorem deficit_sum (P : ℕ → Prop) (e d : ℕ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hsum : ∀ s : Finset ℕ, s.Nonempty → (∀ i ∈ s, P i) →
      ∑ i ∈ s, e i ≤ C + ∑ i ∈ s, d i) :
    Summable (deficit P e d) ∧ ∑' i, deficit P e d i ≤ C := by
  have h0 : 0 ≤ deficit P e d := by
    intro i
    change 0 ≤ (if P i then max (e i - d i) 0 else 0)
    split <;> simp
  have hf (s : Finset ℕ) : ∑ i ∈ s, deficit P e d i ≤ C := by
    let t := s.filter fun i => P i ∧ d i < e i
    have he : ∑ i ∈ s, deficit P e d i = ∑ i ∈ t, (e i - d i) := by
      unfold t
      rw [sum_filter]
      apply sum_congr rfl
      intro i _
      by_cases h : P i
      · rcases lt_or_ge (d i) (e i) with hi|hi
        · simp [deficit,h,hi,max_eq_left (sub_nonneg.mpr hi.le)]
        · simp [deficit,h,hi.not_gt,max_eq_right (sub_nonpos.mpr hi)]
      simp [deficit,h]
    rw [he]
    rcases t.eq_empty_or_nonempty with ht|ht
    · simpa [ht] using hC
    rw [sum_sub_distrib,sub_le_iff_le_add]
    exact hsum t ht fun _ hi => (mem_filter.mp hi).2.1
  exact ⟨summable_of_sum_le h0 hf, Real.tsum_le_of_sum_le h0 hf⟩

/-- The threshold holds throughout a tail of the index set, even for
unbounded sequences with no limit. -/
theorem eventual_excess (P : ℕ → Prop) (e d L : ℕ → ℝ) {C ε δ : ℝ} (hC : 0 ≤ C)
    (hsum : ∀ s : Finset ℕ, s.Nonempty → (∀ i ∈ s, P i) →
      ∑ i ∈ s, e i ≤ C + ∑ i ∈ s, d i)
    (hpoint : ∀ i, P i → ε ≤ e i + L i)
    (hloss : Tendsto L atTop (𝓝 0)) (hδ : δ < ε) :
    ∀ᶠ i in atTop, P i → δ < d i := by
  have ht := (deficit_sum P e d hC hsum).1.tendsto_atTop_zero.add hloss
  rw [zero_add] at ht
  filter_upwards [ht.eventually (gt_mem_nhds (sub_pos.mpr hδ))] with i hi h
  change deficit P e d i + L i < ε - δ at hi
  rw [deficit,ite_eq_left h] at hi
  linarith [le_max_left (e i - d i) 0,hpoint i h]

theorem eventual_prime_excess (e d : ℕ → ℝ) {ε δ : ℝ}
    (hsum : ∀ s : Finset ℕ, s.Nonempty → (∀ p ∈ s, p.Prime ∧ 3 ≤ p) →
      ∑ p ∈ s, e p ≤ 3/2 + ∑ p ∈ s, d p)
    (hpoint : ∀ p : ℕ, p.Prime → 3 ≤ p → ε ≤ e p + loss p)
    (hδ : δ < ε) :
    ∀ᶠ p : ℕ in atTop, p.Prime → 3 ≤ p → δ < d p := by
  have hh := eventual_excess (fun p => p.Prime ∧ 3 ≤ p) e d loss (by norm_num : (0:ℝ) ≤ 3/2)
    hsum (fun p h => hpoint p h.1 h.2) loss_zero hδ
  filter_upwards [hh] with p hp hp' hp3
  exact hp ⟨hp',hp3⟩

theorem large_prime_excess (e d : ℕ → ℝ) {ε δ : ℝ}
    (hsum : ∀ s : Finset ℕ, s.Nonempty → (∀ p ∈ s, p.Prime ∧ 3 ≤ p) →
      ∑ p ∈ s, e p ≤ 3/2 + ∑ p ∈ s, d p)
    (hpoint : ∀ p : ℕ, p.Prime → 3 ≤ p → ε ≤ e p + loss p)
    (hδ : δ < ε) (N : ℕ) :
    ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ N < p ∧ δ < d p := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp (eventual_prime_excess e d hsum hpoint hδ)
  obtain ⟨s,hs,h⟩ := prime_batch (max m N) 1
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < #s by omega)
  obtain ⟨hp',hp3,hpN⟩ := h p hp
  exact ⟨p,hp',hp3,by omega,hm p (by omega) hp' hp3⟩

/-- Application to sequences of functions of two words. The scalar comparison
assumptions refer to the functions on cycle laws, not on path powers. -/
theorem eventual_positive_path_powers (e d : ℕ → ℝ) {ε : ℝ} (hε : 0 < ε)
    (hsum : ∀ s : Finset ℕ, s.Nonempty → (∀ p ∈ s, p.Prime ∧ 3 ≤ p) →
      ∑ p ∈ s, e p ≤ 3/2 + ∑ p ∈ s, d p)
    (hpoint : ∀ p : ℕ, p.Prime → 3 ≤ p → ε ≤ e p + loss p)
    (F : ∀ n, (Cycle.Word n × Cycle.Word n → ℝ) → ℝ)
    (hF : ∀ n w, w ∈ Types.laws (Cycle.Word n × Cycle.Word n) → 0 ≤ F n w)
    (hl : ∀ n, Types.MarginalConcave Prod.fst (F n))
    (hr : ∀ n, Types.MarginalConcave Prod.snd (F n))
    (hd : ∀ p : ℕ, ∀ [NeZero p], p.Prime → 3 ≤ p → d p = F p (Cycle.uniform p))
    : ∀ᶠ p : ℕ in atTop, p.Prime → 3 ≤ p →
      0 < F p (Cycle.iid p (gold 0) (gold 1) (gold 2)) := by
  filter_upwards [eventual_prime_excess e d hsum hpoint hε] with p h hp hp3
  have hpos := h hp hp3
  let _ : NeZero p := ⟨hp.ne_zero⟩
  rw [hd p hp hp3] at hpos
  have ht := Cycle.gold_transfer hp3 (hF p) (hl p) (hr p)
  have hs := Cycle.success_pos hp3 (gold_pos 0) (gold_pos 1) (gold_pos 2)
  rw [Cycle.gold_success hp3] at hs
  exact (mul_pos hs hpos).trans_le ht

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

theorem loss_normalization (p : ℕ) :
    loss p = (3/2) * (4 * (log p / log 2)) / (p-1 : ℝ) := by
  unfold loss
  ring

/-- The extra hypothesis compares values on different alphabets.
The pointwise transfer theorems alone do not supply it. -/
theorem Corner.bridge {I J : Type*} [Fintype I] [Fintype J] {G : I → J → Prop}
    (c : Corner G) {p : Edge G → ℝ} (hp : p ∈ Types.laws (Edge G))
    (hm : IsMaxOn (Types.score row col) (Types.laws (Edge G)) p)
    (H : (Edge G → ℝ) → ℝ)
    (hH : ∀ w ∈ Types.laws (Edge G), 0 ≤ H w)
    (hL : Types.MarginalConcave row H) (hR : Types.MarginalConcave col H)
    (F : ∀ n, (Cycle.Word n × Cycle.Word n → ℝ) → ℝ)
    (hpos : ∀ᶠ r : ℕ in atTop, r.Prime → 3 ≤ r →
      0 < F r (Cycle.iid r (gold 0) (gold 1) (gold 2)))
    (hbound : ∀ r : ℕ, r.Prime → 3 ≤ r →
      F r (Cycle.iid r (gold 0) (gold 1) (gold 2)) ≤ r * H c.target) :
    0 < H c.target ∧ 0 < H p := by
  obtain ⟨m,hm'⟩ := eventually_atTop.mp hpos
  obtain ⟨s,hs,h⟩ := prime_batch m 1
  obtain ⟨r,hr⟩ := card_pos.mp (show 0 < #s by omega)
  obtain ⟨hr',hr3,hrm⟩ := h r hr
  have he := (hm' r hrm.le hr' hr3).trans_le (hbound r hr' hr3)
  have hq := pos_of_mul_pos_right he (by positivity)
  exact ⟨hq,(mul_pos (c.best_attainable hp hm).1 hq).trans_le (c.transfer hp hm hH hL hR)⟩

end ATG.B
