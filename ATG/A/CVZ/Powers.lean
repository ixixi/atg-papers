module

public import ATG.A.CVZ.Orbit

/-! Power estimates on the support in optimized unitary coordinates. -/

@[expose] public section
noncomputable section
namespace ATG.A.CVZ
open Finset Real Matrix Filter Topology
open scoped ComplexConjugate Classical

theorem compact_power {D L : Type} [TopologicalSpace D] [CompactSpace D]
    (f g : D → L → ℝ) {M : ℝ}
    (hf : ∀ i, Continuous (fun d => f d i)) (hg : ∀ i, Continuous (fun d => g d i))
    (hg' : ∀ d i, 0 ≤ g d i) (hM : 0 ≤ M)
    (h : ∀ n : ℕ, ∃ d, ∀ i, f d i ≤ M ∧ f d i ≤ M * (g d i) ^ n) :
    ∃ d, ∀ i, 0 < f d i → 1 ≤ g d i := by
  let s := fun n : ℕ => {d : D | ∀ i, f d i ≤ M * (min 1 (g d i)) ^ n}
  have hc (n) : IsClosed (s n) := by
    unfold s
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i =>
      isClosed_le (hf i) (continuous_const.mul ((continuous_const.min (hg i)).pow n))
  have hn (n) : (s n).Nonempty := by
    obtain ⟨d,hd⟩ := h n
    refine ⟨d,fun i => ?_⟩
    rcases le_total 1 (g d i) with hi|hi
    · simpa [min_eq_left hi] using (hd i).1
    · simpa [min_eq_right hi] using (hd i).2
  have ha (n) : s (n+1) ⊆ s n := by
    intro d hd i
    have hp := le_min zero_le_one (hg' d i)
    exact (hd i).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hp (min_le_left _ _) (Nat.le_succ n)) hM)
  obtain ⟨d,hd⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    s ha hn (hc 0).isCompact hc
  refine ⟨d,fun i hi => ?_⟩
  by_contra! hlow
  have hh := tendsto_pow_atTop_nhds_zero_of_lt_one (hg' d i) hlow
  have hh' : Tendsto (fun n : ℕ => M * g d i ^ n) atTop (𝓝 0) := by
    simpa using hh.const_mul M
  exact hi.not_ge (ge_of_tendsto hh' (Eventually.of_forall fun n => by
    have he := (Set.mem_iInter.mp hd n) i
    simpa only [min_eq_right hlow.le] using he))

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    {x y b : ℝ} {p : I → ℝ} {q : J → ℝ} {r : K → ℝ}
    {T X : Triple I J K}

def formatFactor (X : Triple I J K) :=
  mass X * exp (log (Fintype.card I) + log (Fintype.card J) + log (Fintype.card K))

theorem format_le [Nonempty I] [Nonempty J] [Nonempty K] (X : Triple I J K) :
    mass X ≤ formatFactor X := by
  unfold formatFactor
  exact le_mul_of_one_le_right (mass_nonneg X) (one_le_exp_iff.mpr
    (add_nonneg (add_nonneg (log_nonneg (by exact_mod_cast Fintype.card_pos))
      (log_nonneg (by exact_mod_cast Fintype.card_pos))) (log_nonneg (by exact_mod_cast Fintype.card_pos))))

theorem score_scale (h : State T p q r) (x y b : ℝ) (n : ℕ) :
    exp (score (n*x+1) (n*y+1) (n*b+1) p q r) ≤
      exp (log (Fintype.card I) + log (Fintype.card J) + log (Fintype.card K)) *
      exp (score x y b p q r) ^ n := by
  rw [← Real.log_le_log_iff (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_pow,log_exp,log_exp,log_exp]
  unfold score
  linarith only [h.first.entropy_le,h.second.entropy_le,h.third.entropy_le]

theorem tilt_bound {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1) (x : ℝ) (n : ℕ) :
    u ^ ((n:ℝ)*x+1) ≤ (u^x)^n := by
  rw [rpow_add_one hu.ne', mul_comm (n:ℝ), rpow_mul_natCast hu.le]
  exact mul_le_of_le_one_right (by positivity) hu'

variable [DecidableEq I] [DecidableEq J] [DecidableEq K]

theorem power_witness (hn : X ≠ 0) (hx : 0 ≤ x) (hy : 0 ≤ y) (hb : 0 ≤ b) (n : ℕ) :
    ∃ (U : unitaryGroup I ℂ) (V : unitaryGroup J ℂ) (W : unitaryGroup K ℂ)
      (p : I → ℝ) (q : J → ℝ) (r : K → ℝ), Prob p ∧ Prob q ∧ Prob r ∧
      ∀ i j k, Complex.normSq (localImage U V W X i j k) ≤ formatFactor X *
        (orbitValue x y b X * (p i ^ x * (q j ^ y * r k ^ b))) ^ n := by
  let a := (n:ℝ)*x+1
  let b' := (n:ℝ)*y+1
  let c := (n:ℝ)*b+1
  obtain ⟨U,V,W,p,q,r,T,d,hd,h,he⟩ := exists_optimal hn (by unfold a; positivity : 0 < a)
    (by unfold b'; positivity : 0 < b') (by unfold c; positivity : 0 < c)
  have hq := le_orbit hx hy hb (h.orbit hd he) h
  have hQ := (orbit_pos hx hy hb hn).le
  have hM : 0 ≤ formatFactor X := mul_nonneg (mass_nonneg X) (exp_pos _).le
  have hd' : d ≤ formatFactor X * orbitValue x y b X ^ n := by
    have hm := entropy_mass h a b' c hd
    rw [← he,local_mass (unitary_columns U) (unitary_columns V) (unitary_columns W)] at hm
    refine hm.trans ?_
    rw [formatFactor,mul_assoc]
    exact mul_le_mul_of_nonneg_left ((score_scale h x y b n).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (exp_pos _).le hq _) (exp_pos _).le))
      (mass_nonneg X)
  refine ⟨U,V,W,p,q,r,h.first,h.second,h.third,?_⟩
  intro i j k
  have hp := h.first.pos i
  have hq' := h.second.pos j
  have hr := h.third.pos k
  rw [he]
  by_cases ht : T i j k = 0
  · simp only [Pi.smul_apply,smul_eq_mul,dilate, ht,mul_zero, map_zero]
    positivity
  obtain ⟨hi,hj,hk⟩ := h.support ht
  rw [scaled_normSq _ _ _ _ _ _ _ hd.le i j k hi hj hk, mul_pow, ← mul_assoc (formatFactor X),
    mul_pow (p i ^ x),mul_pow (q j ^ y)]
  have hnn := Complex.normSq_nonneg (T i j k)
  have ht' := (normSq_le_mass T i j k).trans h.mass_eq.le
  apply mul_le_mul hd' _ (by positivity) (by positivity)
  apply mul_le_mul (tilt_bound hi (h.first.one i) x n) _ (by positivity) (by positivity)
  apply mul_le_mul (tilt_bound hj (h.second.one j) y n) _ (by positivity) (by positivity)
  exact (mul_le_of_le_one_right (by positivity) ht').trans (tilt_bound hk (h.third.one k) b n)

end ATG.A.CVZ
