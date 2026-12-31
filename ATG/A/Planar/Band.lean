module

public import ATG.A.Planar.Paired
public import ATG.A.Bridge

/-! Uniform comparison for families of restrictions of a common plane price.
Each member has its own plane price, shared by the three configurations.
The pencil is chosen before the family and the complex parameter. -/

@[expose] public section
noncomputable section
namespace ATG.A.Network

def Ordinary (f : Evaluation) : Prop :=
  ∃ H : NetworkValue, Spectral H ∧ @f = @triangle H left

theorem ordinary_rules {f : Evaluation} (hf : Ordinary f) :
    LocalRules f ∧ Multiplicative f := by
  obtain ⟨H,hs,he⟩ := hf
  change @f = @triangle H left at he
  subst f
  exact triangle_rules H left hs.1

theorem ordinary_excess_of {f : Evaluation} (hf : Ordinary f) {k : ℕ} (hk : 0 < k) :
    3 / 2 * (k:ℝ) + 1 + excess k ≤ bits (f (listTensor (twoBases ℂ k))) := by
  obtain ⟨H,hs,he⟩ := hf
  change @f = @triangle H left at he
  subst f
  exact ordinary_excess H hs hk

theorem ordinary_high_direction (a : ℕ) (ha : 0 < a) :
    ∃ V : Matrix (Fin (2 ^ (64 * a))) (Fin (2 ^ (65 * a))) ℚ,
    ∀ f : Evaluation, Ordinary f →
      0 < value f V ∧ ceiling (2 ^ (64 * a)) (2 ^ (65 * a)) + gain a < bits (value f V) := by
  obtain ⟨V, hV⟩ := power_direction 64 a
  refine ⟨V, fun f hf => ?_⟩
  obtain ⟨hp, hv⟩ := hV f (ordinary_rules hf).1 (ordinary_rules hf).2
  obtain ⟨-, -, hb, hd⟩ := power_sizes 64 a
  refine ⟨hp, ?_⟩
  have hU := ordinary_excess_of hf (k := 64) (by decide)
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

theorem ordinary_band (a : ℕ) (ha : 39 ≤ a) :
    ∃ A V : Matrix (Fin (2 ^ (64*a))) (Fin (2 ^ (65*a))) ℚ,
      Uniform A ∧ ClosePencil A V ∧
      ∀ t : ℂ, t ≠ 0 → ∀ P : Evaluation → Prop, (∃ f : Evaluation, P f) →
        (∀ f : Evaluation, P f → Ordinary f) →
        (∀ f : Evaluation, P f → 0 < f (columns (extend ℂ A + t • extend ℂ V))) ∧
        sInf (prices P (extend ℂ A + t • extend ℂ V)) -
          sSup (prices LocalRules (extend ℂ A)) ∈ Set.Icc (jump (gain a)) ((a:ℝ) / 2) := by
  obtain ⟨hr, hrm, -, -⟩ := power_sizes 64 a
  obtain ⟨A, hu, hA⟩ := low_matrix hr hrm
  obtain ⟨V, hV⟩ := ordinary_high_direction a (by omega)
  obtain ⟨h₁, h₂, -⟩ := linear_gain a ha
  refine ⟨A, V, hu, close_pencil hu V, ?_⟩
  intro t ht P hne hP
  obtain ⟨hp, hl⟩ := separate_prices_of_direction Ordinary (V := V) (g := gain a) (by linarith) hA
    (fun f hf => ⟨(hV f hf).1, (hV f hf).2.le⟩) ht P hne hP (fun _ h => (ordinary_rules h).1)
  obtain ⟨f, hf⟩ := hne
  obtain ⟨hb₁, hb₂⟩ := extremal_local_comparison hr hrm ((uniform_extend_iff ℂ A).mpr hu)
    P hf (fun _ h => ordinary_rules (hP _ h)) (hp f hf)
  have hb := hb₁.trans hb₂
  rw [log_aspect] at hb
  exact ⟨hp, hl, hb⟩

def OrdinarySeparation (r m : ℕ) (K : ℝ) : Prop :=
  ∃ A V : Matrix (Fin r) (Fin m) ℚ, Uniform A ∧ ClosePencil A V ∧
  ∀ t : ℂ, t ≠ 0 → ∀ P : Evaluation → Prop, (∃ f : Evaluation, P f) →
    (∀ f : Evaluation, P f → Ordinary f) →
      (∀ f : Evaluation, P f → 0 < f (columns (extend ℂ A + t • extend ℂ V))) ∧
      K < sInf (prices P (extend ℂ A + t • extend ℂ V)) - sSup (prices LocalRules (extend ℂ A))

theorem ordinary_gap (a : ℕ) (ha : 0 < a) (hg : 0 < gain a) {K : ℝ}
    (hK : K < jump (gain a)) : OrdinarySeparation (2 ^ (64*a)) (2 ^ (65*a)) K := by
  obtain ⟨hr, hrm, -, -⟩ := power_sizes 64 a
  obtain ⟨A, hu, hA⟩ := low_matrix hr hrm
  obtain ⟨V, hV⟩ := ordinary_high_direction a ha
  refine ⟨A, V, hu, close_pencil hu V, ?_⟩
  intro t ht P hne hP
  have h := separate_prices_of_direction Ordinary (V := V) hg hA
    (fun f hf => ⟨(hV f hf).1, (hV f hf).2.le⟩) ht P hne hP (fun _ h => (ordinary_rules h).1)
  exact ⟨h.1, hK.trans_le h.2⟩

theorem ordinary_unbounded (K : ℝ) :
    ∃ a₀ : ℕ, ∀ a : ℕ, a₀ ≤ a → OrdinarySeparation (2 ^ (64*a)) (2 ^ (65*a)) K := by
  obtain ⟨n, hn⟩ := gain_unbounded K
  refine ⟨n+1, fun a ha => ?_⟩
  obtain ⟨hg, hK⟩ := hn a (by omega)
  exact ordinary_gap a (by omega) (by linarith) hK

theorem ordinary_five_bits : OrdinarySeparation (2 ^ (64*64)) (2 ^ (65*64)) 5 :=
  ordinary_gap 64 (by decide) (by linarith [gain64]) jump64

theorem no_ordinary_extension {f : Evaluation} (hd : DimensionBound f) : ¬ Ordinary f := by
  intro hf
  have h := ordinary_excess_of hf (k := 64) (by decide)
  have hp := twoBases_positive (ordinary_rules hf).1.1 (ordinary_rules hf).1.2.2 64
  have hu := quantum_two_bases hd 64 hp
  linarith [excess64_bound]

end ATG.A.Network
