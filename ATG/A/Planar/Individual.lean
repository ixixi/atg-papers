module

public import ATG.A.Planar.Consequences
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic

@[expose] public section

/-! Pointwise comparison when even the initial and final systems and
triangles may differ. The rational realization uses one segment for all
of them, with equal quantum prices at its rational endpoints. -/

noncomputable section
namespace ATG.A.Network

variable {r m : ℕ}

theorem PlacedTriangle.local_value (T : PlacedTriangle) :
    ∃ f : Evaluation, LocalRules f ∧ Multiplicative f ∧
      ∀ {I J K : Type} [Fintype I] [Fintype J] [Fintype K] (X : Triple I J K),
        X ≠ 0 → T.read X = bits (f X) := by
  let P := T.reposition.system
  obtain ⟨hf,hm⟩ := ordinary_rules (plane_ordinary P)
  refine ⟨onTriangle P,hf,hm,?_⟩
  intro I J K _ _ _ X hx
  rw [← T.price_eq]
  exact triangle_bits P _ (zero_lt_one.trans_le (one_le_price hf.1 hf.2.2 hx))

theorem local_ceiling {A : Matrix (Fin r) (Fin m) ℂ} (ha : columns A ≠ 0)
    {f : Evaluation} (hf : LocalRules f) :
    bits (f (columns A)) ≤ sSup (prices LocalRules A) := by
  refine le_csSup ?_ ⟨f,hf,rfl⟩
  refine ⟨3 / 2 * Real.logb 2 m,?_⟩
  rintro _ ⟨g,hg,rfl⟩
  have hl : 0 < g (columns A) := zero_lt_one.trans_le (one_le_price hg.1 hg.2.2 ha)
  have hh := list_price_bound hg.1 (triple_diagonal hg) A
  rw [Fintype.card_fin] at hh
  exact mul_le_mul_of_nonneg_left (Real.logb_le_logb_of_le (by norm_num) hl hh) (by norm_num)

theorem single_prices (T : PlacedTriangle) (Z : Matrix (Fin r) (Fin m) ℂ) :
    trianglePrices (fun U => U = T) Z = {T.read (columns Z)} := by
  ext y
  constructor
  · rintro ⟨_,rfl,rfl⟩
    rfl
  · intro h
    exact ⟨T,rfl,h⟩

theorem independent_prices {A B : Matrix (Fin r) (Fin m) ℂ}
    (hr : 0 < r) (hrm : r ≤ m) (hA : Uniform A) (hB : columns B ≠ 0)
    (T U : PlacedTriangle) :
    T.read (columns B) - sSup (prices LocalRules A) ≤
      T.read (columns B) - U.read (columns A) ∧
    T.read (columns B) - U.read (columns A) ≤ Real.logb 2 ((m:ℝ) / r) / 2 := by
  obtain ⟨f,hf,hm,hU⟩ := U.local_value
  obtain ⟨g,hg,_,hT⟩ := T.local_value
  have hp := (uniform_benchmark hr hrm hf hm (copying_input hf hm) hA).1
  have ha : columns A ≠ 0 := by
    intro he
    rw [he,zero_price hf.1 hf.2.2] at hp
    exact lt_irrefl _ hp
  rw [hU _ ha,hT _ hB]
  exact ⟨sub_le_sub_left (local_ceiling ha hf) _,
    one_sided_variation hr hrm hf hm hg hA
      (zero_lt_one.trans_le (one_le_price hg.1 hg.2.2 hB))⟩

def TwoPrices (a : ℕ) (A B : Matrix (Fin r) (Fin m) ℂ) : Prop :=
  ∀ T U : PlacedTriangle,
    let d := T.read (columns B) - U.read (columns A)
    d ∈ Set.Icc (jump (gain a)) ((a:ℝ) / 2) ∧ 0.15 * a - 5.8 < d ∧ (a = 64 → 5 < d)

theorem Universal.individual {a : ℕ}
    {A V : Matrix (Fin (2 ^ (64*a))) (Fin (2 ^ (65*a))) ℚ}
    (hu : Universal a A V) (hA : Uniform A) {t : ℂ} (ht : t ≠ 0) :
    TwoPrices a (extend ℂ A) (extend ℂ A + t • extend ℂ V) := by
  intro T U
  obtain ⟨hr,hrm,_,_⟩ := power_sizes 64 a
  obtain ⟨hc,hg⟩ := hu (fun S => S = T) ⟨T,rfl⟩ t ht
  rw [single_prices,csInf_singleton] at hg
  obtain ⟨hl,hb⟩ := independent_prices hr hrm ((uniform_extend_iff ℂ A).mpr hA) hc T U
  rw [log_aspect] at hb
  exact ⟨⟨hg.1.1.trans hl,hb⟩,hg.2.1.trans_le hl,fun h => (hg.2.2 h).trans_le hl⟩

def RationalPair (a : ℕ) (A B : Matrix (Fin r) (Fin m) ℚ) : Prop :=
  Uniform A ∧ Uniform B ∧ SameSigns (extend ℝ A) (extend ℝ B) ∧
    bits (CVZ.quantum (1/3) (1/3) (1/3) (columns (extend ℂ A))) =
      bits (CVZ.quantum (1/3) (1/3) (1/3) (columns (extend ℂ B))) ∧
    TwoPrices a (extend ℂ A) (extend ℂ B)

theorem Universal.rational {a : ℕ}
    {A V : Matrix (Fin (2 ^ (64*a))) (Fin (2 ^ (65*a))) ℚ}
    (hu : Universal a A V) (hA : Uniform A) (hv : ClosePencil A V)
    (N : Matrix (Fin (2 ^ (64*a))) (Fin (2 ^ (65*a))) ℝ → ℝ)
    (hN : ∀ u : ℝ, 0 ≤ u → N (u • extend ℝ V) = u * N (extend ℝ V))
    {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧ (∃ t : ℚ, 0 < t ∧ (t:ℝ) < δ) ∧
      ∀ t : ℚ, 0 < t → (t:ℝ) < δ →
        N (extend ℝ (A + t • V) - extend ℝ A) < ε ∧ RationalPair a A (A + t • V) := by
  obtain ⟨δ,hd,hle,hex,hs,hb⟩ := hv N hN ε he
  refine ⟨δ,hd,hle,hex,?_⟩
  intro t ht ht'
  obtain ⟨hr,hrm,_,_⟩ := power_sizes 64 a
  have hh := hs _ (by exact_mod_cast ht.le) ht'
  have hB := hb t ht ht'
  rw [← extend_pencil] at hh
  refine ⟨hh.2,hA,(uniform_extend_iff ℂ _).mp hB,hh.1,
    quantum_uniform_no_gap hr hrm ((uniform_extend_iff ℂ A).mpr hA) hB,?_⟩
  rw [extend_pencil]
  exact hu.individual hA (by exact_mod_cast ht.ne')

theorem Universal.neighbors {a : ℕ}
    {A V : Matrix (Fin (2 ^ (64*a))) (Fin (2 ^ (65*a))) ℚ}
    (hu : Universal a A V) (hA : Uniform A) (hv : ClosePencil A V)
    (N : Seminorm ℝ (Matrix (Fin (2 ^ (64*a))) (Fin (2 ^ (65*a))) ℝ))
    {ε : ℝ} (he : 0 < ε) :
    ∃ B, N (extend ℝ B - extend ℝ A) < ε ∧ RationalPair a A B := by
  have hN (u : ℝ) (h : 0 ≤ u) : N (u • extend ℝ V) = u * N (extend ℝ V) := by
    rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg h]
  obtain ⟨_,_,_,⟨t,ht,ht'⟩,h⟩ := hu.rational hA hv N hN he
  exact ⟨A + t • V,h t ht ht'⟩

end ATG.A.Network
