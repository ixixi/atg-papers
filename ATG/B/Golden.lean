module

public import ATG.B.Optimizer
public import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! The optimal edge law of the three-edge path. -/

@[expose] public section
noncomputable section

namespace ATG.B

open ATG.Types Real
open scoped goldenRatio

/-- The edges are ordered 00, 10, 01. -/
def leftBit (e : Fin 3) : Bool := decide (e = 1)
def rightBit (e : Fin 3) : Bool := decide (e = 2)

def gold (e : Fin 3) : ℝ := if e = 0 then φ⁻¹ ^ 3 else φ⁻¹ ^ 2

theorem gold_pos (e : Fin 3) : 0 < gold e := by
  have := goldenRatio_pos
  unfold gold
  split <;> positivity

theorem inv_phi_sum : φ⁻¹ ^ 2 + φ⁻¹ = 1 := by
  have := goldenRatio_pos
  rw [inv_pow, inv_eq_one_div, inv_eq_one_div, div_add_div _ _ (pow_ne_zero 2 goldenRatio_ne_zero)
    goldenRatio_ne_zero, div_eq_iff (mul_ne_zero (pow_ne_zero 2 goldenRatio_ne_zero)
    goldenRatio_ne_zero)]
  rw [goldenRatio_sq]
  linarith [goldenRatio_sq]

theorem centre_sum : φ⁻¹ ^ 3 + φ⁻¹ ^ 2 = φ⁻¹ := by
  linear_combination φ⁻¹ * inv_phi_sum

theorem gold_mem : gold ∈ laws (Fin 3) := by
  refine ⟨fun e => (gold_pos e).le, ?_⟩
  simp only [Fin.sum_univ_succ, Finset.sum_of_isEmpty, add_zero]
  change φ⁻¹ ^ 3 + (φ⁻¹ ^ 2 + φ⁻¹ ^ 2) = 1
  linarith [inv_phi_sum, centre_sum]

theorem gold_marginals :
    marginal leftBit gold false = φ⁻¹ ∧ marginal leftBit gold true = φ⁻¹ ^ 2 ∧
    marginal rightBit gold false = φ⁻¹ ∧ marginal rightBit gold true = φ⁻¹ ^ 2 := by
  simp only [marginal, Fin.sum_univ_succ, Finset.sum_of_isEmpty, add_zero]
  simp [leftBit, rightBit]
  simpa [gold] using centre_sum

theorem gold_weight (e : Fin 3) : weight leftBit rightBit gold e = φ⁻¹ ^ 5 := by
  obtain ⟨hl, hl', hr, hr'⟩ := gold_marginals
  rw [weight]
  have : e = 0 ∨ e = 1 ∨ e = 2 := by omega
  rcases this with rfl|rfl|rfl
  · change φ⁻¹ ^ 3 * marginal leftBit gold false * marginal rightBit gold false = _
    rw [hl, hr]
    ring
  · change φ⁻¹ ^ 2 * marginal leftBit gold true * marginal rightBit gold false = _
    rw [hl', hr]
    ring
  · change φ⁻¹ ^ 2 * marginal leftBit gold false * marginal rightBit gold true = _
    rw [hl, hr']
    ring

theorem gold_optimal :
    score leftBit rightBit gold = 5/2 * log φ ∧
    ∀ q ∈ laws (Fin 3), q ≠ gold → score leftBit rightBit q < score leftBit rightBit gold := by
  have := goldenRatio_pos
  obtain ⟨h, h'⟩ := certify leftBit rightBit gold_mem (by positivity) gold_weight
  refine ⟨?_, h'⟩
  rw [h, log_pow, log_inv]
  ring

theorem gold_threshold : φ⁻¹ ^ 2 < 5/12 ∧ (φ⁻¹ ^ 2)^2 / (1 - φ⁻¹ ^ 2) = φ⁻¹ ^ 3 := by
  have := goldenRatio_pos
  constructor
  · have h : 3/2 < φ := by nlinarith [goldenRatio_sq, one_lt_goldenRatio]
    rw [inv_pow, inv_eq_one_div, div_lt_div_iff₀ (pow_pos this 2) (by norm_num)]
    linarith [goldenRatio_sq]
  · rw [show 1 - φ⁻¹ ^ 2 = φ⁻¹ by linarith [inv_phi_sum]]
    field_simp

end ATG.B
