module

public import ATG.A.Plane
public import ATG.A.Gain

/-! Separate the infimum over the expensive systems from the supremum over
all three-rule evaluations. No extremizer is required. -/

@[expose] public section
noncomputable section
namespace ATG.A

variable {r m : ℕ}

def ceiling (r m : ℕ) := baseline r m + 3 / 2 + Real.logb 2 (degree r m)

theorem high_direction (a : ℕ) (ha : 0 < a) :
    ∃ V : Matrix (Fin (2 ^ (64 * a))) (Fin (2 ^ (65 * a))) ℚ,
    ∀ f : Evaluation, Planar f →
      0 < value f V ∧ ceiling (2 ^ (64 * a)) (2 ^ (65 * a)) + gain a < bits (value f V) := by
  obtain ⟨V, hV⟩ := power_direction 64 a
  refine ⟨V, fun f hf => ?_⟩
  obtain ⟨hp, hv⟩ := hV f hf.1 hf.2.1
  obtain ⟨-, -, hb, hd⟩ := power_sizes 64 a
  refine ⟨hp, ?_⟩
  have hU := planar_excess hf (k := 64) (by decide)
  have hz : 97 + 0.18088 < bits (f (listTensor (twoBases ℂ 64))) := by
    push_cast at hU
    linarith [excess64_bound]
  have hh := mul_lt_mul_of_pos_left hz (by exact_mod_cast ha : 0 < (a:ℝ))
  change baseline (2 ^ (64 * a)) (2 ^ ((64 + 1) * a)) + 3 / 2 +
    Real.logb 2 (degree (2 ^ (64 * a)) (2 ^ ((64 + 1) * a))) + gain a < _
  rw [hb, hd]
  unfold gain draws
  push_cast
  linarith

theorem low_matrix (hr : 0 < r) (hrm : r ≤ m) :
    ∃ A : Matrix (Fin r) (Fin m) ℚ, Uniform A ∧
    ∀ f : Evaluation, LocalRules f → 0 < value f A ∧ bits (value f A) ≤ ceiling r m := by
  obtain ⟨_, -, hs⟩ := low_price_pair hr hrm
  obtain ⟨P, S, -, -, -, hU, h⟩ := hs (fun _ => Set.univ) fun _ => Set.infinite_univ
  exact ⟨P * S, hU, fun f hf => h f hf.1 hf.2.1 hf.2.2⟩

theorem common_ceiling {v a b U g : ℝ} (hv : 0 < v) (ha : 0 < a)
    (hlo : bits a ≤ U) (hhi : U + g ≤ bits v) (hg : 0 < g) (ht : v - a ≤ b) :
    0 < b ∧ U + jump g ≤ bits b := by
  let u : ℝ := 2 ^ (U / (3 / 2))
  have hu : 0 < u := by unfold u; positivity
  have he : bits u = U := by
    unfold bits u
    rw [Real.logb_rpow (by norm_num) (by norm_num)]
    ring
  have hl : a ≤ u := by
    rw [← Real.logb_le_logb (by norm_num : (1:ℝ) < 2) ha hu]
    unfold bits at hlo he
    linarith
  obtain ⟨hb, hj⟩ := transfer_bits hu hv hg (by linarith) ((sub_le_sub_left hl v).trans ht)
  exact ⟨hb, by linarith⟩

/-- Transfer at any nonzero complex parameter, with an arbitrary ceiling.
Only the first two local rules enter. Neither matrix has to be uniform. -/
theorem complex_transfer {A V : Matrix (Fin r) (Fin m) ℂ} {f : Evaluation}
    (hm : MonotoneLocal f) (hd : AdditiveBlocks f)
    {U g : ℝ} (hg : 0 < g) (ha : 0 < f (columns A)) (hv : 0 < f (columns V))
    (hl : bits (f (columns A)) ≤ U) (hu : U + g ≤ bits (f (columns V)))
    {t : ℂ} (ht : t ≠ 0) :
    0 < f (columns (A + t • V)) ∧ U + jump g ≤ bits (f (columns (A + t • V))) := by
  apply common_ceiling hv ha hl hu hg
  rw [columns_pencil]
  exact (pencil_estimate hm hd _ _ ht).1

def prices (P : Evaluation → Prop) (Z : Matrix (Fin r) (Fin m) ℂ) : Set ℝ :=
  {x | ∃ f : Evaluation, P f ∧ x = bits (f (columns Z))}

theorem separate_prices_of_direction (Q : Evaluation → Prop)
    {A V : Matrix (Fin r) (Fin m) ℚ} {g : ℝ} (hg : 0 < g)
    (hA : ∀ f : Evaluation, LocalRules f → 0 < value f A ∧ bits (value f A) ≤ ceiling r m)
    (hV : ∀ f : Evaluation, Q f → 0 < value f V ∧ ceiling r m + g ≤ bits (value f V))
    {t : ℂ} (ht : t ≠ 0) (P : Evaluation → Prop) (hne : ∃ f : Evaluation, P f)
    (hP : ∀ f : Evaluation, P f → Q f) (hQ : ∀ f : Evaluation, Q f → LocalRules f) :
    (∀ f : Evaluation, P f → 0 < f (columns (extend ℂ A + t • extend ℂ V))) ∧
    jump g ≤ sInf (prices P (extend ℂ A + t • extend ℂ V)) -
      sSup (prices LocalRules (extend ℂ A)) := by
  obtain ⟨f₀, hf₀⟩ := hne
  have aux (f : Evaluation) (hf : P f) :
      0 < f (columns (extend ℂ A + t • extend ℂ V)) ∧
      ceiling r m + jump g ≤ bits (f (columns (extend ℂ A + t • extend ℂ V))) := by
    have h := hQ f (hP f hf)
    obtain ⟨ha, hl⟩ := hA f h
    obtain ⟨hv, hu⟩ := hV f (hP f hf)
    exact complex_transfer h.1 h.2.1 hg ha hv hl hu ht
  have hlo : sSup (prices LocalRules (extend ℂ A)) ≤ ceiling r m := by
    refine csSup_le ⟨_, f₀, hQ f₀ (hP f₀ hf₀), rfl⟩ ?_
    rintro _ ⟨f, hf, rfl⟩
    exact (hA f hf).2
  have hhi : ceiling r m + jump g ≤ sInf (prices P (extend ℂ A + t • extend ℂ V)) := by
    refine le_csInf ⟨_, f₀, hf₀, rfl⟩ ?_
    rintro _ ⟨f, hf, rfl⟩
    exact (aux f hf).2
  exact ⟨fun f hf => (aux f hf).1, by linarith⟩

theorem separate_prices {A V : Matrix (Fin r) (Fin m) ℚ} {g : ℝ} (hg : 0 < g)
    (hA : ∀ f : Evaluation, LocalRules f → 0 < value f A ∧ bits (value f A) ≤ ceiling r m)
    (hV : ∀ f : Evaluation, Planar f → 0 < value f V ∧ ceiling r m + g ≤ bits (value f V))
    {t : ℂ} (ht : t ≠ 0) (P : Evaluation → Prop) (hne : ∃ f : Evaluation, P f)
    (hP : ∀ f : Evaluation, P f → Planar f) :
    (∀ f : Evaluation, P f → 0 < f (columns (extend ℂ A + t • extend ℂ V))) ∧
    jump g ≤ sInf (prices P (extend ℂ A + t • extend ℂ V)) -
      sSup (prices LocalRules (extend ℂ A)) :=
  separate_prices_of_direction Planar hg hA hV ht P hne hP (fun _ h => h.1)

/-- Geometry on a real interval. The matrix remains rational at rational
parameters, and the analytic comparison works on the punctured complex line. -/
def ClosePencil (A V : Matrix (Fin r) (Fin m) ℚ) : Prop :=
  ∀ N : Matrix (Fin r) (Fin m) ℝ → ℝ,
    (∀ u : ℝ, 0 ≤ u → N (u • extend ℝ V) = u * N (extend ℝ V)) →
    ∀ ε : ℝ, 0 < ε →
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧ (∃ t : ℚ, 0 < t ∧ (t:ℝ) < δ) ∧
      (∀ u : ℝ, 0 ≤ u → u < δ →
        SameSigns (extend ℝ A) (extend ℝ A + u • extend ℝ V) ∧
        N ((extend ℝ A + u • extend ℝ V) - extend ℝ A) < ε) ∧
      (∀ t : ℚ, 0 < t → (t:ℝ) < δ → Uniform (extend ℂ (A + t • V)))

theorem close_pencil {A : Matrix (Fin r) (Fin m) ℚ} (hA : Uniform A)
    (V : Matrix (Fin r) (Fin m) ℚ) : ClosePencil A V := by
  intro N hN ε hε
  obtain ⟨δ, hd, he, hs⟩ := small_segment hA V N hN hε
  obtain ⟨t, ht, ht'⟩ := exists_rat_btwn hd
  refine ⟨δ, hd, he, ⟨t, by exact_mod_cast ht, ht'⟩, hs, ?_⟩
  intro u hu hu'
  rw [uniform_extend_iff, ← uniform_extend_iff ℝ, extend_pencil]
  exact (hs _ (by exact_mod_cast hu.le) hu').1.uniform

def Separation (r m : ℕ) (K : ℝ) : Prop :=
  ∃ A V : Matrix (Fin r) (Fin m) ℚ, Uniform A ∧ ClosePencil A V ∧
  ∀ t : ℂ, t ≠ 0 → ∀ P : Evaluation → Prop, (∃ f : Evaluation, P f) →
    (∀ f : Evaluation, P f → Planar f) →
      (∀ f : Evaluation, P f → 0 < f (columns (extend ℂ A + t • extend ℂ V))) ∧
      K < sInf (prices P (extend ℂ A + t • extend ℂ V)) - sSup (prices LocalRules (extend ℂ A))

theorem amplified_gap (a : ℕ) (ha : 0 < a) (hg : 0 < gain a) {K : ℝ}
    (hK : K < jump (gain a)) : Separation (2 ^ (64*a)) (2 ^ (65*a)) K := by
  obtain ⟨hr, hrm, -, -⟩ := power_sizes 64 a
  obtain ⟨A, hu, hA⟩ := low_matrix hr hrm
  obtain ⟨V, hV⟩ := high_direction a ha
  refine ⟨A, V, hu, close_pencil hu V, ?_⟩
  intro t ht P hne hP
  have h := separate_prices (V := V) hg hA
    (fun f hf => ⟨(hV f hf).1, (hV f hf).2.le⟩) ht P hne hP
  exact ⟨h.1, hK.trans_le h.2⟩

theorem unbounded_gap (K : ℝ) :
    ∃ a₀ : ℕ, ∀ a : ℕ, a₀ ≤ a → Separation (2 ^ (64*a)) (2 ^ (65*a)) K := by
  obtain ⟨n, hn⟩ := gain_unbounded K
  refine ⟨n+1, fun a ha => ?_⟩
  obtain ⟨hg, hK⟩ := hn a (by omega)
  exact amplified_gap a (by omega) (by linarith) hK

theorem five_bit_gap : Separation (2 ^ (64*64)) (2 ^ (65*64)) 5 :=
  amplified_gap 64 (by decide) (by linarith [gain64]) jump64

end ATG.A
