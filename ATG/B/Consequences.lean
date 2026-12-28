module

public import ATG.B.PrimeSelection

/-! Success mass, normalization and sharp unnormalized transfer. -/
@[expose] public section
noncomputable section

namespace ATG.B

open ATG.Types Finset Filter

variable {E I J : Type*} [Fintype E] {f : E → I} {g : E → J}
  {p q : E → ℝ} {s : ℝ}

theorem test_mass (hq : q ∈ laws E)
    {a : I → ℝ} {b : J → ℝ}
    (h : ∀ e, p e * a (f e) * b (g e) = s * q e) :
    (∑ e, p e * a (f e) * b (g e)) = s ∧
    (0 < s → ∀ e, p e * a (f e) * b (g e) / s = q e) := by
  constructor
  · simp only [h,← mul_sum,hq.2,mul_one]
  · intro hs e
    rw [h,mul_div_cancel_left₀ _ hs.ne']

theorem feasible_transfer (hp : p ∈ laws E) (hq : q ∈ laws E)
    (hs : s ∈ feasible f g q p) {F : (E → ℝ) → ℝ}
    (hF : ∀ w ∈ laws E, 0 ≤ F w) (hf : MarginalConcave f F) (hg : MarginalConcave g F) :
    s * F q ≤ F p :=
  (mul_le_mul_of_nonneg_right ((optimum f g q p).2 hs) (hF q hq)).trans
    (value_transfer hp hq hF hf hg)

/-- Quantify over the entire class, without a normalization at the target. -/
theorem sharp_coefficient (f : E → I) (g : E → J) (hp : p ∈ laws E) (hq : q ∈ laws E) :
    (∀ F : (E → ℝ) → ℝ, (∀ w ∈ laws E, 0 ≤ F w) → MarginalConcave f F →
      MarginalConcave g F → s * F q ≤ F p) ↔ s ≤ value f g q p := by
  constructor
  · intro h
    obtain ⟨hF,hf,hg,he⟩ := value_normalized f g hq
    simpa only [he,mul_one] using h _ hF hf hg
  · intro hs F hF hf hg
    exact (mul_le_mul_of_nonneg_right hs (hF q hq)).trans (value_transfer hp hq hF hf hg)

/-- The same value is the pointwise least nonnegative majorant of the
single-target reward in the marginally concave class. -/
theorem least_majorant (f : E → I) (g : E → J) (hp : p ∈ laws E) (hq : q ∈ laws E) :
    IsLeast ((fun F : (E → ℝ) → ℝ => F p) ''
      {F | (∀ w ∈ laws E, 0 ≤ F w) ∧ MarginalConcave f F ∧ MarginalConcave g F ∧ 1 ≤ F q})
      (value f g q p) := by
  obtain ⟨hF,hf,hg,he⟩ := value_normalized f g hq
  refine ⟨⟨_,⟨hF,hf,hg,he.ge⟩,rfl⟩,?_⟩
  rintro _ ⟨F,⟨hF',hf',hg',h1⟩,rfl⟩
  exact (le_mul_of_one_le_right (hF p hp) h1).trans (value_transfer hp hq hF' hf' hg')

theorem eventual_path_bound (e d : ℕ → ℝ) {ε δ : ℝ} (hδ : δ < ε)
    (hsum : ∀ s : Finset ℕ, s.Nonempty → (∀ p ∈ s, p.Prime ∧ 3 ≤ p) →
      ∑ p ∈ s, e p ≤ 3/2 + ∑ p ∈ s, d p)
    (hpoint : ∀ p : ℕ, p.Prime → 3 ≤ p → ε ≤ e p + loss p)
    (F : ∀ n, (Cycle.Word n × Cycle.Word n → ℝ) → ℝ)
    (hF : ∀ n w, w ∈ Types.laws (Cycle.Word n × Cycle.Word n) → 0 ≤ F n w)
    (hl : ∀ n, Types.MarginalConcave Prod.fst (F n))
    (hr : ∀ n, Types.MarginalConcave Prod.snd (F n))
    (hd : ∀ p : ℕ, ∀ [NeZero p], p.Prime → 3 ≤ p → d p = F p (Cycle.uniform p)) :
    ∀ᶠ p : ℕ in atTop, p.Prime → 3 ≤ p →
      Cycle.success p (gold 0) (gold 1) (gold 2) * δ <
      F p (Cycle.iid p (gold 0) (gold 1) (gold 2)) := by
  filter_upwards [eventual_prime_excess e d hsum hpoint hδ] with p h hpr hp3
  have hgt := h hpr hp3
  let _ : NeZero p := ⟨hpr.ne_zero⟩
  rw [hd p hpr hp3] at hgt
  have ht := Cycle.gold_transfer hp3 (hF p) (hl p) (hr p)
  rw [← Cycle.gold_success hp3] at ht
  exact (mul_lt_mul_of_pos_left hgt (Cycle.success_pos hp3
    (gold_pos 0) (gold_pos 1) (gold_pos 2))).trans_le ht

end ATG.B
