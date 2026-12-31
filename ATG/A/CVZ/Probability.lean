module

public import ATG.A.Entropy

/-! Probability identities for the variational formula with natural logarithms. -/

@[expose] public section

noncomputable section
namespace ATG.A.CVZ
open Real Finset

variable {I J : Type} [Fintype I] [Fintype J] {p : I → ℝ} {q : J → ℝ}

structure Prob (p : I → ℝ) : Prop where
  pos : ∀ i, 0 ≤ p i
  total : ∑ i, p i = 1

theorem Prob.nonempty (h : Prob p) : Nonempty I := by
  by_contra! he
  simpa using h.total

theorem Prob.one (h : Prob p) (i : I) : p i ≤ 1 := by
  rw [← h.total]
  exact single_le_sum (fun i _ => h.pos i) (mem_univ i)

theorem Prob.entropy_nonneg (h : Prob p) : 0 ≤ entropyNat p :=
  neg_nonneg.mpr (sum_nonpos fun i _ =>
    mul_nonpos_of_nonneg_of_nonpos (h.pos i) (log_nonpos (h.pos i) (h.one i)))

theorem Prob.entropy_le (h : Prob p) : entropyNat p ≤ log (Fintype.card I) := by
  have := h.nonempty
  simpa using gibbs h.pos h.total (w := fun _ => 1) (fun _ => zero_le_one)
    (C := Fintype.card I) (by simp) (by positivity) (fun _ _ => zero_lt_one)

def independent (p : I → ℝ) (q : J → ℝ) (ij : I × J) := p ij.1 * q ij.2

theorem Prob.independent (hp : Prob p) (hq : Prob q) : Prob (CVZ.independent p q) := by
  refine ⟨fun ij => mul_nonneg (hp.pos _) (hq.pos _), ?_⟩
  simp [CVZ.independent, Fintype.sum_prod_type, ← mul_sum, hq.total, hp.total]

theorem log_term (x y : ℝ) : x*y*log (x*y) = (x*log x)*y + x*(y*log y) := by
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · simp [hy]
  rw [log_mul hx hy]
  ring

theorem entropy_independent (hp : Prob p) (hq : Prob q) :
    entropyNat (independent p q) = entropyNat p + entropyNat q := by
  simp only [entropyNat, independent, Fintype.sum_prod_type, log_term, sum_add_distrib,
    ← mul_sum, ← sum_mul, hp.total, hq.total, one_mul, mul_one, neg_add]

def mixture (a b : ℝ) (p : I → ℝ) (q : J → ℝ) : I ⊕ J → ℝ
  | .inl i => a * p i
  | .inr j => b * q j

theorem Prob.mixture {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1)
    (hp : Prob p) (hq : Prob q) : Prob (CVZ.mixture a b p q) := by
  constructor
  · rintro (i|j)
    · exact mul_nonneg ha (hp.pos _)
    · exact mul_nonneg hb (hq.pos _)
  · simp [CVZ.mixture, Fintype.sum_sum_type, ← mul_sum, hp.total, hq.total, hab]

theorem entropy_mixture (a b : ℝ) (hp : Prob p) (hq : Prob q) :
    entropyNat (mixture a b p q) =
      a*(entropyNat p - log a) + b*(entropyNat q - log b) := by
  simp only [entropyNat, mixture, Fintype.sum_sum_type, log_term, sum_add_distrib,
    ← mul_sum, hp.total, hq.total]
  ring

theorem entropy_uniform {c : ℝ} (h : Prob p) (he : ∀ i, p i = c) :
    entropyNat p = log (Fintype.card I) := by
  have := h.nonempty
  have hc : (Fintype.card I : ℝ) * c = 1 := by simpa [he] using h.total
  have hc' : c = (Fintype.card I : ℝ)⁻¹ := eq_inv_of_mul_eq_one_right hc
  simp only [entropyNat, he, Finset.sum_const, card_univ, nsmul_eq_mul, ← mul_assoc, hc,
    one_mul]
  rw [hc', log_inv, neg_neg]

end ATG.A.CVZ
