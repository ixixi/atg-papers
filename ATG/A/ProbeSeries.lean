module

public import ATG.A.Probes
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.Calculus.MeanValue

/-! A rapidly converging series with nested denominators. -/

@[expose] public section
noncomputable section
namespace ATG.A
open Finset Filter

def probeDen : ℕ → ℕ
  | 0 => 4
  | n + 1 => 2 ^ (2 ^ probeDen n)

def probeTerm (n : ℕ) := (probeDen n:ℝ)⁻¹

def probePartial (n : ℕ) := ∑ i ∈ range (n+1), probeTerm i

def explicitProbe := ∑' i, probeTerm i

theorem probe_den_pos (n : ℕ) : 0 < probeDen n := by
  cases n <;> rw [probeDen] <;> positivity

theorem probe_den_dvd (n : ℕ) : probeDen n ∣ probeDen (n+1) := by
  obtain ⟨d,hd⟩ : ∃ d : ℕ, probeDen n = 2 ^ d := by
    cases n with
    | zero => exact ⟨2,rfl⟩
    | succ n => exact ⟨2 ^ probeDen n,rfl⟩
  rw [probeDen,hd]
  exact Nat.pow_dvd_pow _ (Nat.lt_two_pow_self.trans Nat.lt_two_pow_self).le

theorem probe_den_growth (n : ℕ) : 2 * probeDen n ≤ probeDen (n+1) := by
  rw [probeDen]
  exact le_trans (Nat.mul_le_mul_left 2 Nat.lt_two_pow_self.le)
    (by rw [← pow_succ']; exact Nat.pow_le_pow_right (by decide) Nat.lt_two_pow_self)

theorem probe_den_mono : StrictMono probeDen := strictMono_nat_of_lt_succ fun n => by
  have := probe_den_growth n
  have := probe_den_pos n
  omega

theorem probe_term_pos (n : ℕ) : 0 < probeTerm n :=
  inv_pos.mpr (by exact_mod_cast probe_den_pos n)

theorem probe_term_half (n : ℕ) : 2 * probeTerm (n+1) ≤ probeTerm n := by
  have h : (2:ℝ) * probeDen n ≤ probeDen (n+1) := by exact_mod_cast probe_den_growth n
  have h₁ : (0:ℝ) < probeDen n := by exact_mod_cast probe_den_pos n
  have h₂ : (0:ℝ) < probeDen (n+1) := by exact_mod_cast probe_den_pos _
  unfold probeTerm
  field_simp
  exact h

theorem probe_summable : Summable probeTerm := by
  refine summable_of_ratio_norm_eventually_le (by norm_num : (1:ℝ)/2 < 1) (.of_forall ?_)
  intro n
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (probe_term_pos _),abs_of_pos (probe_term_pos _)]
  linarith [probe_term_half n]

theorem probe_tail (n : ℕ) : ∑' i, probeTerm (i+n) ≤ 2 * probeTerm n := by
  apply ((summable_nat_add_iff n).mpr probe_summable).tsum_le_of_sum_range_le
  intro j
  induction j generalizing n with
  | zero => simp; exact (probe_term_pos n).le
  | succ j ih =>
    rw [sum_range_succ',zero_add]
    simp_rw [Nat.add_assoc, Nat.add_comm 1 n]
    linarith [ih (n+1),probe_term_half n]

theorem explicit_probe_mem : explicitProbe ∈ Set.Ioo (0:ℝ) 1 := by
  have hl := probe_summable.sum_le_tsum {0} (fun i _ => (probe_term_pos i).le)
  rw [sum_singleton] at hl
  refine ⟨(probe_term_pos _).trans_le hl,?_⟩
  have hu := probe_tail 0
  norm_num [probeTerm,probeDen] at hu
  exact lt_of_le_of_lt hu (by norm_num)

theorem partial_bounds (n : ℕ) : 0 ≤ probePartial n ∧ probePartial n ≤ explicitProbe ∧
    explicitProbe - probePartial n ≤ 2 * probeTerm (n+1) := by
  refine ⟨sum_nonneg (fun _ _ => (probe_term_pos _).le),
    probe_summable.sum_le_tsum _ (fun i _ => (probe_term_pos i).le),?_⟩
  rw [explicitProbe,← probe_summable.sum_add_tsum_nat_add (n+1),probePartial,add_sub_cancel_left]
  exact probe_tail _

theorem partial_mono : StrictMono probePartial := by
  apply strictMono_nat_of_lt_succ
  intro n
  unfold probePartial
  rw [sum_range_succ _ (n+1)]
  exact lt_add_of_pos_right _ (probe_term_pos _)

theorem partial_numerator (n : ℕ) :
    ∃ p : ℕ, p ≤ probeDen n ∧ probePartial n = (p:ℝ) / probeDen n := by
  have he : ∃ p : ℕ, probePartial n * probeDen n = (p:ℝ) := by
    induction n with
    | zero => exact ⟨1,by norm_num [probePartial,probeTerm,probeDen]⟩
    | succ n ih =>
      obtain ⟨p,hp⟩ := ih
      obtain ⟨k,hk⟩ := probe_den_dvd n
      have hh : (probeDen (n+1):ℝ) ≠ 0 := by exact_mod_cast (probe_den_pos _).ne'
      refine ⟨p*k+1,?_⟩
      rw [probePartial,sum_range_succ _ (n+1),add_mul,probeTerm,inv_mul_cancel₀ hh,hk]
      push_cast
      unfold probePartial at hp
      rw [← mul_assoc,hp]
  obtain ⟨p,hp⟩ := he
  have hq : (0:ℝ) < probeDen n := by exact_mod_cast probe_den_pos _
  refine ⟨p,?_,(eq_div_iff hq.ne').mpr hp⟩
  have h : (p:ℝ) ≤ probeDen n := by
    rw [← hp]
    exact mul_le_of_le_one_left hq.le ((partial_bounds n).2.1.trans explicit_probe_mem.2.le)
  exact_mod_cast h

end ATG.A
