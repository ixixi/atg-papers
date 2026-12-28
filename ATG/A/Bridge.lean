module

public import ATG.A.Quantum
public import ATG.A.Separation

/-! Applications of the finite spectral copying theorem, with its hypotheses
checked separately. The one-copy obstruction to extension needs no copying. -/

@[expose] public section
noncomputable section
namespace ATG.A

/-- Append the marked label carried in the second coordinate of each reader. -/
def markCopy {I J K : Type} {q : ℕ} (X : Triple (I × Fin q) (J × Fin q) K) :
    Triple (I × Fin q) (J × Fin q) (K × Fin q) :=
  fun i j k => if k.2 = i.2 then X i j k.1 else 0

/-- External input from Euclidean geometry, §2.2 and Proposition 5.2.
Name the at most three quotient sites by elements of Fin 3. Only the two
displayed sets and singletons matter for δ. The copying theorem, in bits,
is used for any nonzero tensor with a marked label at each reader. -/
def SpectralCopying : Prop :=
  ∀ f : Evaluation, MonotoneLocal f → AdditiveBlocks f → Multiplicative f →
    (∀ {I J K : Type} [Fintype I] [Fintype J] [Fintype K],
      f (0 : Triple I J K) = 0) →
    (∀ {I J K : Type} [Fintype I] [Fintype J] [Fintype K],
      ∀ X : Triple I J K, X ≠ 0 → 1 ≤ f X) →
    TripleDiagonal f →
    ∃ (a b z : Fin 3) (δ : Finset (Fin 3) → ℝ),
      (∀ i, δ {i} = 0) ∧
      δ {a, b} = bits (f (wire (Fin 2))) ∧
      δ {a, b, z} = bits (f (listTensor (1 : Matrix (Fin 2) (Fin 2) ℂ))) ∧
      (a ≠ b → z ≠ a → z ≠ b →
        ∀ {I J K : Type} [Fintype I] [Fintype J] [Fintype K] {q : ℕ}, 0 < q →
          ∀ X : Triple (I × Fin q) (J × Fin q) K, X ≠ 0 →
            (∀ i j k, X i j k ≠ 0 → i.2 = j.2) →
            bits (f (markCopy X)) ≤ bits (f X) + (δ {a, b, z} - δ {a, b}) * Real.logb 2 q)

theorem binary_prices {f : Evaluation} (hf : LocalRules f) :
    bits (f (wire (Fin 2))) = 1 ∧
      bits (f (listTensor (1 : Matrix (Fin 2) (Fin 2) ℂ))) = 3 / 2 := by
  constructor
  · have he : bits (f (wire (Fin 2))) = Real.logb 2 (Fintype.card (Fin 2)) :=
      wire_bits hf.2.2
    rw [he, Fintype.card_fin, Nat.cast_ofNat, Real.logb_self_eq_one (by norm_num)]
  · have he : f (listTensor (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 2 := by
      simpa using triple_diagonal hf (Fin 2)
    rw [he, bits, Real.logb_self_eq_one (by norm_num), mul_one]

theorem quotient_distinct {a b z : Fin 3} {δ : Finset (Fin 3) → ℝ}
    (hs : ∀ i, δ {i} = 0) (hab : δ {a, b} = 1) (hall : δ {a, b, z} = 3 / 2) :
    a ≠ b ∧ z ≠ a ∧ z ≠ b := by
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    simp [hs] at hab
  · rintro rfl
    rw [show ({z, b, z} : Finset (Fin 3)) = {z, b} by ext; simp; tauto] at hall
    linarith
  · rintro rfl
    rw [show ({a, z, z} : Finset (Fin 3)) = {a, z} by simp] at hall
    linarith

theorem markCopy_ne_zero {I J K : Type} {q : ℕ} {X : Triple (I × Fin q) (J × Fin q) K}
    (hx : X ≠ 0) : markCopy X ≠ 0 := by
  intro h
  apply hx
  funext i j k
  simpa [markCopy] using congrFun (congrFun (congrFun h i) j) (k, i.2)

/-- The general common-label estimate, including the zero array. -/
theorem copy_factor (h : SpectralCopying) {f : Evaluation} (hf : LocalRules f)
    (hp : Multiplicative f) {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    {q : ℕ} (hq : 0 < q) (X : Triple (I × Fin q) (J × Fin q) K)
    (hl : ∀ i j k, X i j k ≠ 0 → i.2 = j.2) :
    f (markCopy X) ≤ f X * (q : ℝ) ^ (1 / 3 : ℝ) := by
  by_cases hx : X = 0
  · have hz : markCopy X = 0 := by subst X; funext i j k; simp [markCopy]
    rw [hz, hx, zero_price hf.1 hf.2.2, zero_price hf.1 hf.2.2, zero_mul]
  obtain ⟨a, b, z, δ, hs, hab, hall, hc⟩ := h f hf.1 hf.2.1 hp (zero_price hf.1 hf.2.2)
    (fun _ hX => one_le_price hf.1 hf.2.2 hX) (triple_diagonal hf)
  rw [(binary_prices hf).1] at hab
  rw [(binary_prices hf).2] at hall
  obtain ⟨h₁,h₂,h₃⟩ := quotient_distinct hs hab hall
  have hb := hc h₁ h₂ h₃ hq X hx hl
  rw [hall, hab] at hb
  have hx' : 0 < f X := zero_lt_one.trans_le (one_le_price hf.1 hf.2.2 hx)
  have hy : 0 < f (markCopy X) :=
    zero_lt_one.trans_le (one_le_price hf.1 hf.2.2 (markCopy_ne_zero hx))
  rw [← Real.logb_le_logb (by norm_num : (1:ℝ) < 2) hy (by positivity),
    Real.logb_mul hx'.ne' (by positivity), Real.logb_rpow_eq_mul_logb_of_pos (by positivity)]
  unfold bits at hb
  linarith

theorem copying_input (h : SpectralCopying) {f : Evaluation} (hf : LocalRules f)
    (hp : Multiplicative f) : CopyLaw f := by
  intro r m hm M
  apply copy_factor h hf hp hm (listTensor M)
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

theorem one_sided_variation {r m : ℕ} (hs : SpectralCopying) (hr : 0 < r) (hrm : r ≤ m)
    {f g : Evaluation} (hf : LocalRules f) (hp : Multiplicative f) (hg : LocalRules g)
    {A B : Matrix (Fin r) (Fin m) ℂ} (ha : Uniform A) (hb : 0 < g (columns B)) :
    bits (g (columns B)) - bits (f (columns A)) ≤ Real.logb 2 ((m:ℝ) / r) / 2 :=
  uniform_variation hr hrm hf hp (copying_input hs hf hp) hg ha hb

theorem absolute_variation {r m : ℕ} (hs : SpectralCopying) (hr : 0 < r) (hrm : r ≤ m)
    {f g : Evaluation} (hf : LocalRules f) (hp : Multiplicative f)
    (hg : LocalRules g) (hq : Multiplicative g)
    {A B : Matrix (Fin r) (Fin m) ℂ} (ha : Uniform A) (hb : Uniform B) :
    |bits (g (columns B)) - bits (f (columns A))| ≤ Real.logb 2 ((m:ℝ) / r) / 2 := by
  have ha' := (uniform_benchmark hr hrm hf hp (copying_input hs hf hp) ha).1
  have hb' := (uniform_benchmark hr hrm hg hq (copying_input hs hg hq) hb).1
  rw [abs_sub_le_iff]
  exact ⟨one_sided_variation hs hr hrm hf hp hg ha hb',
    one_sided_variation hs hr hrm hg hq hf hb ha'⟩

theorem universal_bounds {r m : ℕ} (hs : SpectralCopying)
    (hr : 0 < r) (hrm : r ≤ m) {f : Evaluation} (hf : LocalRules f)
    (hp : Multiplicative f) {A : Matrix (Fin r) (Fin m) ℂ} (ha : Uniform A) :
    0 < f (columns A) ∧ baseline r m ≤ bits (f (columns A)) ∧
    bits (f (columns A)) ≤ 3 / 2 * Real.logb 2 m := by
  obtain ⟨hx, hb⟩ := uniform_benchmark hr hrm hf hp (copying_input hs hf hp) ha
  refine ⟨hx, hb, ?_⟩
  have hu := list_price_bound hf.1 (triple_diagonal hf) A
  rw [Fintype.card_fin] at hu
  exact mul_le_mul_of_nonneg_left
    (Real.logb_le_logb_of_le (by norm_num) hx hu) (by norm_num)

/-- Positive values at arbitrary B for a nonempty planar family suffice.
Uniformity is used only for A. A single witness bounds both extrema. -/
theorem extremal_comparison {r m : ℕ} (hs : SpectralCopying) (hr : 0 < r) (hrm : r ≤ m)
    {A B : Matrix (Fin r) (Fin m) ℂ} (ha : Uniform A)
    (P : Evaluation → Prop) {f : Evaluation} (hf : P f)
    (hP : ∀ f : Evaluation, P f → Planar f)
    (hb : 0 < f (columns B)) :
    sInf (prices P B) - sSup (prices LocalRules A) ≤ bits (f (columns B)) - bits (f (columns A)) ∧
    bits (f (columns B)) - bits (f (columns A)) ≤ Real.logb 2 ((m:ℝ) / r) / 2 := by
  have h := hP f hf
  have h₁ := (uniform_benchmark hr hrm h.1 h.2.1 (copying_input hs h.1 h.2.1) ha).1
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
  exact ⟨sub_le_sub hB hA, one_sided_variation hs hr hrm h.1 h.2.1 h.1 ha hb⟩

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
theorem amplified_band (hs : SpectralCopying) (a : ℕ) (ha : 39 ≤ a) :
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
  obtain ⟨hb₁, hb₂⟩ := extremal_comparison hs hr hrm ((uniform_extend_iff ℂ A).mpr hu)
    P hf hP (hp f hf)
  have hb := hb₁.trans hb₂
  rw [log_aspect] at hb
  exact ⟨hp, hl, hb⟩

theorem quantum_no_gap {r m : ℕ} (hs : SpectralCopying) (hr : 0 < r) (hrm : r ≤ m)
    {f : Evaluation} (hf : QuantumData f)
    {A B : Matrix (Fin r) (Fin m) ℂ} (ha : Uniform A) (hb : Uniform B) :
    bits (f (columns A)) = bits (f (columns B)) := by
  have hc : CopyLaw f := copying_input hs (quantum_local hf) hf.2.2.1
  exact (quantum_benchmark hr hrm hf hc ha).trans (quantum_benchmark hr hrm hf hc hb).symm

theorem quantum_two_bases {f : Evaluation} (hf : DimensionBound f) (k : ℕ)
    (hp : 0 < f (listTensor (twoBases ℂ k))) :
    bits (f (listTensor (twoBases ℂ k))) ≤ 3 / 2 * (k:ℝ) + 1 := by
  have hu := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) hp (hf _)
  rw [Fintype.card_sum, card_word, ← two_mul] at hu
  push_cast at hu
  rw [Real.logb_rpow_eq_mul_logb_of_pos (by positivity),
    Real.logb_mul (by positivity) (by positivity),
    Real.logb_mul (by positivity) (by positivity),
    Real.logb_mul (by positivity) (by positivity), Real.logb_pow,
    Real.logb_self_eq_one (by norm_num)] at hu
  unfold bits
  linarith

theorem no_planar_extension {f : Evaluation} (hd : DimensionBound f) : ¬ Planar f := by
  intro hf
  have h := planar_excess hf (k := 64) (by decide)
  have hp := twoBases_positive hf.1.1 hf.1.2.2 64
  have hu := quantum_two_bases hd 64 hp
  linarith [excess64_bound]

end ATG.A
