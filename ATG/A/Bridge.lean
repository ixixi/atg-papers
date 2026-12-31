module

public import ATG.A.Quantum
public import ATG.A.Separation

public import ATG.A.Copying

/-! Uniform price comparisons and the obstruction to a planar extension. -/

@[expose] public section
noncomputable section
namespace ATG.A

theorem copying_input {f : Evaluation} (hf : LocalRules f) (hp : Multiplicative f) :
    CopyLaw f := by
  intro r m hm M
  apply weighted_copy (by norm_num) (original_weight.mpr ⟨hf,hp⟩) hm (listTensor M)
  intro i j k hn
  by_cases hij : i = j
  · rw [hij]
  · simp [listTensor, hij] at hn

theorem geometric_benchmark {r m : ℕ} (hr : 0 < r) (hm : 0 < m) :
    bits (((m : ℝ) * m * r) ^ (1 / 3 : ℝ)) = baseline r m := by
  rw [bits, Real.logb_rpow_eq_mul_logb_of_pos (by positivity),
    Real.logb_mul (by positivity) (by positivity), Real.logb_mul (by positivity) (by positivity)]
  unfold baseline
  ring

theorem one_sided_variation {r m : ℕ} (hr : 0 < r) (hrm : r ≤ m)
    {f g : Evaluation} (hf : LocalRules f) (hp : Multiplicative f) (hg : LocalRules g)
    {A B : Matrix (Fin r) (Fin m) ℂ} (ha : Uniform A) (hb : 0 < g (columns B)) :
    bits (g (columns B)) - bits (f (columns A)) ≤ Real.logb 2 ((m:ℝ) / r) / 2 :=
  uniform_variation hr hrm hf hp (copying_input hf hp) hg ha hb

theorem absolute_variation {r m : ℕ} (hr : 0 < r) (hrm : r ≤ m)
    {f g : Evaluation} (hf : LocalRules f) (hp : Multiplicative f)
    (hg : LocalRules g) (hq : Multiplicative g)
    {A B : Matrix (Fin r) (Fin m) ℂ} (ha : Uniform A) (hb : Uniform B) :
    |bits (g (columns B)) - bits (f (columns A))| ≤ Real.logb 2 ((m:ℝ) / r) / 2 := by
  have ha' := (uniform_benchmark hr hrm hf hp (copying_input hf hp) ha).1
  have hb' := (uniform_benchmark hr hrm hg hq (copying_input hg hq) hb).1
  rw [abs_sub_le_iff]
  exact ⟨one_sided_variation hr hrm hf hp hg ha hb',
    one_sided_variation hr hrm hg hq hf hb ha'⟩

theorem universal_bounds {r m : ℕ}
    (hr : 0 < r) (hrm : r ≤ m) {f : Evaluation} (hf : LocalRules f)
    (hp : Multiplicative f) {A : Matrix (Fin r) (Fin m) ℂ} (ha : Uniform A) :
    0 < f (columns A) ∧ baseline r m ≤ bits (f (columns A)) ∧
    bits (f (columns A)) ≤ 3 / 2 * Real.logb 2 m := by
  obtain ⟨hx, hb⟩ := uniform_benchmark hr hrm hf hp (copying_input hf hp) ha
  refine ⟨hx, hb, ?_⟩
  have hu := list_price_bound hf.1 (triple_diagonal hf) A
  rw [Fintype.card_fin] at hu
  exact mul_le_mul_of_nonneg_left
    (Real.logb_le_logb_of_le (by norm_num) hx hu) (by norm_num)

/-- Positive values at arbitrary B for a nonempty planar family suffice.
Uniformity is used only for A. A single witness bounds both extrema. -/
theorem extremal_local_comparison {r m : ℕ} (hr : 0 < r) (hrm : r ≤ m)
    {A B : Matrix (Fin r) (Fin m) ℂ} (ha : Uniform A)
    (P : Evaluation → Prop) {f : Evaluation} (hf : P f)
    (hP : ∀ f : Evaluation, P f → LocalRules f ∧ Multiplicative f)
    (hb : 0 < f (columns B)) :
    sInf (prices P B) - sSup (prices LocalRules A) ≤ bits (f (columns B)) - bits (f (columns A)) ∧
    bits (f (columns B)) - bits (f (columns A)) ≤ Real.logb 2 ((m:ℝ) / r) / 2 := by
  have h := hP f hf
  have h₁ := (uniform_benchmark hr hrm h.1 h.2 (copying_input h.1 h.2) ha).1
  have hx : columns A ≠ 0 := by
    intro he
    rw [he, zero_price h.1.1 h.1.2.2] at h₁
    exact lt_irrefl _ h₁
  have hy : columns B ≠ 0 := by
    intro he
    rw [he, zero_price h.1.1 h.1.2.2] at hb
    exact lt_irrefl _ hb
  have hu : BddAbove (prices LocalRules A) := by
    refine ⟨3 / 2 * Real.logb 2 m, ?_⟩
    rintro _ ⟨g, hg, rfl⟩
    have hl : 0 < g (columns A) := zero_lt_one.trans_le (one_le_price hg.1 hg.2.2 hx)
    have hh := list_price_bound hg.1 (triple_diagonal hg) A
    rw [Fintype.card_fin] at hh
    exact mul_le_mul_of_nonneg_left
      (Real.logb_le_logb_of_le (by norm_num) hl hh) (by norm_num)
  have hl : BddBelow (prices P B) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨g, hg, rfl⟩
    have hg' := (hP g hg).1
    exact mul_nonneg (by norm_num)
      (Real.logb_nonneg (by norm_num) (one_le_price hg'.1 hg'.2.2 hy))
  have hB : sInf (prices P B) ≤ bits (f (columns B)) := csInf_le hl ⟨f, hf, rfl⟩
  have hA : bits (f (columns A)) ≤ sSup (prices LocalRules A) := le_csSup hu ⟨f, h.1, rfl⟩
  exact ⟨sub_le_sub hB hA, one_sided_variation hr hrm h.1 h.2 h.1 ha hb⟩

theorem extremal_comparison {r m : ℕ} (hr : 0 < r) (hrm : r ≤ m)
    {A B : Matrix (Fin r) (Fin m) ℂ} (ha : Uniform A)
    (P : Evaluation → Prop) {f : Evaluation} (hf : P f)
    (hP : ∀ f : Evaluation, P f → Planar f)
    (hb : 0 < f (columns B)) :
    sInf (prices P B) - sSup (prices LocalRules A) ≤ bits (f (columns B)) - bits (f (columns A)) ∧
    bits (f (columns B)) - bits (f (columns A)) ≤ Real.logb 2 ((m:ℝ) / r) / 2 :=
  extremal_local_comparison hr hrm ha P hf (fun u h => ⟨(hP u h).1, (hP u h).2.1⟩) hb

theorem log_aspect (k a : ℕ) :
    Real.logb 2 ((((2 : ℕ) ^ ((k+1)*a) : ℕ) : ℝ) / (((2 : ℕ) ^ (k*a) : ℕ) : ℝ)) = a := by
  push_cast
  rw [Real.logb_div (by positivity) (by positivity), Real.logb_pow, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num)]
  push_cast
  ring

theorem linear_gain (a : ℕ) (ha : 39 ≤ a) :
    0 < 0.15 * (a:ℝ) - 5.8 ∧ 0.15 * (a:ℝ) - 5.8 < gain a - 3 / 2 ∧
      gain a - 3 / 2 ≤ jump (gain a) := by
  have h : (39:ℝ) ≤ a := by exact_mod_cast ha
  refine ⟨by linarith, by linarith [gain_bound a ha], jump_lower ?_⟩
  linarith [gain_bound a ha]

/-- Quantitative comparison for both extrema, uniformly on the punctured
complex line, with the same sign-preserving real segment. -/
theorem amplified_band (a : ℕ) (ha : 39 ≤ a) :
    ∃ A V : Matrix (Fin (2 ^ (64*a))) (Fin (2 ^ (65*a))) ℚ,
      Uniform A ∧ ClosePencil A V ∧
      ∀ t : ℂ, t ≠ 0 → ∀ P : Evaluation → Prop, (∃ f : Evaluation, P f) →
        (∀ f : Evaluation, P f → Planar f) →
        (∀ f : Evaluation, P f → 0 < f (columns (extend ℂ A + t • extend ℂ V))) ∧
        sInf (prices P (extend ℂ A + t • extend ℂ V)) -
          sSup (prices LocalRules (extend ℂ A)) ∈ Set.Icc (jump (gain a)) ((a:ℝ) / 2) := by
  obtain ⟨hr, hrm, -, -⟩ := power_sizes 64 a
  obtain ⟨A, hu, hA⟩ := low_matrix hr hrm
  obtain ⟨V, hV⟩ := high_direction a (by omega)
  obtain ⟨h₁, h₂, -⟩ := linear_gain a ha
  refine ⟨A, V, hu, close_pencil hu V, ?_⟩
  intro t ht P hne hP
  obtain ⟨hp, hl⟩ := separate_prices (V := V) (g := gain a) (by linarith) hA
    (fun f hf => ⟨(hV f hf).1, (hV f hf).2.le⟩) ht P hne hP
  obtain ⟨f, hf⟩ := hne
  obtain ⟨hb₁, hb₂⟩ := extremal_comparison hr hrm ((uniform_extend_iff ℂ A).mpr hu)
    P hf hP (hp f hf)
  have hb := hb₁.trans hb₂
  rw [log_aspect] at hb
  exact ⟨hp, hl, hb⟩

theorem quantum_no_gap {r m : ℕ} (hr : 0 < r) (hrm : r ≤ m)
    {f : Evaluation} (hf : QuantumData f)
    {A B : Matrix (Fin r) (Fin m) ℂ} (ha : Uniform A) (hb : Uniform B) :
    bits (f (columns A)) = bits (f (columns B)) := by
  have hc : CopyLaw f := copying_input (quantum_local hf) hf.2.2.1
  exact (quantum_benchmark hr hrm hf hc ha).trans (quantum_benchmark hr hrm hf hc hb).symm

theorem two_bases_dimension {f : Evaluation} (k : ℕ)
    (hd : f (listTensor (twoBases ℂ k)) ≤
      ((Fintype.card (Word k ⊕ Word k):ℝ) * Fintype.card (Word k ⊕ Word k) *
        Fintype.card (Word k)) ^ (1/3:ℝ))
    (hp : 0 < f (listTensor (twoBases ℂ k))) :
    bits (f (listTensor (twoBases ℂ k))) ≤ 3 / 2 * (k:ℝ) + 1 := by
  have hu := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) hp hd
  rw [Fintype.card_sum, card_word, ← two_mul] at hu
  push_cast at hu
  rw [Real.logb_rpow_eq_mul_logb_of_pos (by positivity),
    Real.logb_mul (by positivity) (by positivity),
    Real.logb_mul (by positivity) (by positivity),
    Real.logb_mul (by positivity) (by positivity), Real.logb_pow,
    Real.logb_self_eq_one (by norm_num)] at hu
  unfold bits
  linarith

theorem quantum_two_bases {f : Evaluation} (hf : DimensionBound f) (k : ℕ)
    (hp : 0 < f (listTensor (twoBases ℂ k))) :
    bits (f (listTensor (twoBases ℂ k))) ≤ 3 / 2 * (k:ℝ) + 1 := by
  exact two_bases_dimension k (hf _) hp

theorem no_planar_extension {f : Evaluation} (hd : DimensionBound f) : ¬ Planar f := by
  intro hf
  have h := planar_excess hf (k := 64) (by decide)
  have hp := twoBases_positive hf.1.1 hf.1.2.2 64
  have hu := quantum_two_bases hd 64 hp
  linarith [excess64_bound]

end ATG.A
