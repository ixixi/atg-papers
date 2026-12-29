module

public import ATG.Cancellation.GhzMoving
public import Mathlib.Tactic.NoncommRing

/-! Correct an approximate idempotent inside a varying algebra by a cubic polynomial. -/

@[expose] public section
noncomputable section
namespace ATG.Cancellation.Moving

open Module Filter
open scoped Topology

variable {E : Type} [NormedRing E] [NormedAlgebra ℂ E] [FiniteDimensional ℂ E]

def err (x : E) := x * x - x

def step (x : E) := x - (x + x - 1) * err x

omit [NormedAlgebra ℂ E] [FiniteDimensional ℂ E] in
theorem err_step (x : E) : err (step x) = (4 * err x - 3) * err x * err x := by
  unfold step err
  noncomm_ring

theorem correct (s : Submodule ℂ E) (hs : ∀ x ∈ s, step x ∈ s) (p x : E)
    (hx : x ∈ s) (K δ : ℝ) (hK : 0 < K)
    (hδ : ∀ y, dist y p < δ → ‖y + y - 1‖ ≤ K / 2 ∧ ‖4 * err y - 3‖ * ‖err y‖ ≤ 1 / 2)
    (hnear : K * ‖err x‖ + dist x p < δ) :
    ∃ y ∈ s, y * y = y ∧ dist y x ≤ K * ‖err x‖ := by
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  let W := {y : E | y ∈ s ∧ dist y x + K * ‖err y‖ ≤ K * ‖err x‖}
  have hw : IsClosed W := by
    change IsClosed ((s : Set E) ∩ {y : E | dist y x + K * ‖err y‖ ≤ K * ‖err x‖})
    apply s.isClosed_of_finiteDimensional.inter
    exact isClosed_le (by unfold err; fun_prop) continuous_const
  have hc : IsCompact W := (isCompact_closedBall x (K * ‖err x‖)).of_isClosed_subset hw
    (by intro y hy; exact Metric.mem_closedBall.mpr (le_trans
      (le_add_of_nonneg_right (mul_nonneg hK.le (norm_nonneg _))) hy.2))
  obtain ⟨y,hy,hmin⟩ := hc.exists_isMinOn (f := fun y => ‖err y‖)
    ⟨x,hx,by simp⟩ (by unfold err; fun_prop)
  have hdist := le_trans (le_add_of_nonneg_right (mul_nonneg hK.le (norm_nonneg _))) hy.2
  obtain ⟨h1,h2⟩ := hδ y (lt_of_le_of_lt (dist_triangle y x p)
    (lt_of_le_of_lt (add_le_add_left hdist _) hnear))
  have hd : dist (step y) y ≤ K / 2 * ‖err y‖ := by
    rw [dist_eq_norm,step,sub_right_comm,sub_self,zero_sub,norm_neg]
    exact le_trans (norm_mul_le _ _) (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
  have he : ‖err (step y)‖ ≤ 1 / 2 * ‖err y‖ := by
    rw [err_step]
    exact le_trans (norm_mul_le _ _) (mul_le_mul_of_nonneg_right
      (le_trans (norm_mul_le _ _) h2) (norm_nonneg _))
  have hy' : step y ∈ W := by
    refine ⟨hs y hy.1,le_trans ?_ hy.2⟩
    linarith [dist_triangle (step y) y x, mul_le_mul_of_nonneg_left he hK.le]
  have hz : ‖err y‖ ≤ ‖err (step y)‖ := hmin hy'
  exact ⟨y,hy.1,sub_eq_zero.mp (norm_eq_zero.mp
    (show ‖err y‖ = 0 by linarith [norm_nonneg (err y)])),hdist⟩

theorem Upper.idempotent {s : ℕ → Submodule ℂ E} {t : Submodule ℂ E}
    (h : Upper s t) (hd : ∀ n, finrank ℂ (s n) = finrank ℂ t) (hs : ∀ n x, x ∈ s n → step x ∈ s n)
    (p : E) (ht : p ∈ t) (hp : p * p = p) :
    ∃ z : ℕ → E, (∀ n, z n ∈ s n) ∧ (∀ n, z n * z n = z n) ∧ Tendsto z atTop (𝓝 p) := by
  obtain ⟨x,hx,hlim⟩ := h.lift hd p ht
  let K := 2 * (‖p + p - 1‖ + 1)
  have hK : 0 < K := by unfold K; positivity
  have hc : Continuous (fun y : E => ‖y + y - 1‖) := by fun_prop
  have he : Continuous (fun y : E => ‖4 * err y - 3‖ * ‖err y‖) := by unfold err; fun_prop
  have hu : ∀ᶠ y in 𝓝 p, ‖y + y - 1‖ ≤ K / 2 ∧ ‖4 * err y - 3‖ * ‖err y‖ ≤ 1 / 2 := by
    refine ((hc.tendsto p).eventually (gt_mem_nhds (a := K / 2) ?_)).and
      ((he.tendsto p).eventually (gt_mem_nhds (a := 1 / 2) ?_)) |>.mono ?_
    · unfold K; linarith
    · simp [err,hp]
    · exact fun y hy => ⟨hy.1.le,hy.2.le⟩
  obtain ⟨δ,hδ,hball⟩ := Metric.eventually_nhds_iff.mp hu
  have hh : Tendsto (fun n => K * ‖err (x n)‖ + dist (x n) p) atTop (𝓝 0) := by
    have ha : Continuous (fun y : E => K * ‖err y‖ + dist y p) := by unfold err; fun_prop
    simpa [Function.comp_def,err,hp] using (ha.tendsto p).comp hlim
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hh.eventually (gt_mem_nhds hδ))
  have hstep (n : ℕ) : ∃ y ∈ s n, y*y = y ∧ (N ≤ n → dist y (x n) ≤ K * ‖err (x n)‖) := by
    by_cases hn : N ≤ n
    · obtain ⟨y,hy,hj,hb⟩ := correct (s n) (hs n) p (x n) (hx n) K δ hK hball (hN n hn)
      exact ⟨y,hy,hj,fun _ => hb⟩
    · exact ⟨0,(s n).zero_mem,zero_mul _,fun hn' => (hn hn').elim⟩
  choose z hz hi hb using hstep
  refine ⟨z,hz,hi,Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  filter_upwards [eventually_ge_atTop N, hh.eventually (gt_mem_nhds hε)] with n hn he
  exact lt_of_le_of_lt (dist_triangle (z n) (x n) p)
    (lt_of_le_of_lt (add_le_add_left (hb _ hn) _) he)

end ATG.Cancellation.Moving
