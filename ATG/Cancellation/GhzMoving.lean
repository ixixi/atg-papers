module

public import ATG.Cancellation.DegLimit

/-! Lifting vectors along a sequence of subspaces with constant dimension. -/

@[expose] public section
noncomputable section
namespace ATG.Cancellation.Moving

open Module Filter
open scoped Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

/-- Limits of vectors along arbitrary subsequences belong to the specified space. -/
def Upper (s : ℕ → Submodule ℂ E) (t : Submodule ℂ E) : Prop :=
  ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ (x : ℕ → E), (∀ n, x n ∈ s (φ n)) →
    ∀ y, Tendsto x atTop (𝓝 y) → y ∈ t

variable {s : ℕ → Submodule ℂ E} {t : Submodule ℂ E}

theorem Upper.estimate (h : Upper s t) (p : E →ₗ[ℂ] E) (hp : ∀ u ∈ t, p u = 0)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ u ∈ s n, ‖p u‖ ≤ ε * ‖u‖ := by
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  by_contra! hn
  obtain ⟨φ,hφ,hb⟩ := extraction_of_frequently_atTop hn
  choose x hx hbad using hb
  have hne (n : ℕ) : ‖x n‖ ≠ 0 := by
    intro he
    simpa [norm_eq_zero.mp he] using hbad n
  let y (n : ℕ) := (‖x n‖ : ℂ)⁻¹ • x n
  have hy (n : ℕ) : y n ∈ Metric.sphere (0 : E) 1 := by
    simp [y,norm_smul,hne n]
  obtain ⟨u,_,ψ,hψ,hu⟩ := (isCompact_sphere _ _).tendsto_subseq hy
  have hs : u ∈ t := h (φ ∘ ψ) (hφ.comp hψ) (y ∘ ψ)
    (fun n => (s _).smul_mem _ (hx (ψ n))) u hu
  have he : ε ≤ ‖p u‖ := by
    refine ge_of_tendsto ((p.continuous_of_finiteDimensional.tendsto _).comp hu).norm ?_
    filter_upwards with n
    simp only [Function.comp_apply, y, map_smul, norm_smul, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_norm]
    rw [le_inv_mul_iff₀ (lt_of_le_of_ne (norm_nonneg _) (hne (ψ n)).symm),mul_comm]
    exact (hbad _).le
  rw [hp _ hs, norm_zero] at he
  exact (not_lt.mpr he) hε

theorem Upper.lift (h : Upper s t) (hd : ∀ n, finrank ℂ (s n) = finrank ℂ t)
    (u : E) (hu : u ∈ t) :
    ∃ x : ℕ → E, (∀ n, x n ∈ s n) ∧ Tendsto x atTop (𝓝 u) := by
  classical
  let p := t.subtype.leftInverse
  let q := LinearMap.id - t.subtype.comp p
  have hq : ∀ u ∈ t, q u = 0 := by
    intro x hx
    exact sub_eq_zero.mpr (congrArg t.subtype
      (LinearMap.leftInverse_apply_of_inj t.ker_subtype ⟨x,hx⟩)).symm
  have hm : ∀ᶠ n in atTop, ∃ x ∈ s n, p x = ⟨u,hu⟩ ∧ ‖x‖ ≤ 2 * ‖u‖ := by
    filter_upwards [h.estimate q hq (1/2) (by norm_num)] with n hn
    let f := p.comp (s n).subtype
    have hi : Function.Injective f := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro x hx
      have he : q x = x.val := by
        change x.val - t.subtype (f x) = x.val
        rw [hx,map_zero,sub_zero]
      have hj := hn x x.property
      rw [he] at hj
      exact Subtype.ext (norm_eq_zero.mp (by linarith [norm_nonneg x.val]))
    have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (hd n) (f := f)).mp hi
    obtain ⟨x,hx⟩ := hs ⟨u,hu⟩
    refine ⟨x,x.property,hx,?_⟩
    have he : q x = x.val - u := by
      change x.val - t.subtype (f x) = x.val - u
      rw [hx]
      rfl
    have hj := hn x x.property
    rw [he] at hj
    linarith [norm_sub_norm_le x.val u]
  obtain ⟨N,hN⟩ := eventually_atTop.1 hm
  have he (n : ℕ) : ∃ x ∈ s n, N ≤ n → p x = ⟨u,hu⟩ ∧ ‖x‖ ≤ 2 * ‖u‖ := by
    by_cases hNn : N ≤ n
    · obtain ⟨x,hx,h⟩ := hN n hNn
      exact ⟨x,hx,fun _ => h⟩
    · exact ⟨0,(s n).zero_mem,fun h => (hNn h).elim⟩
  choose x hx hpx using he
  refine ⟨x,hx,Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  let δ := ε / (2 * ‖u‖ + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  filter_upwards [eventually_ge_atTop N,h.estimate q hq δ hδ] with n hn hn'
  obtain ⟨he,hb⟩ := hpx n hn
  have heq : dist (x n) u = ‖q (x n)‖ := by
    rw [dist_eq_norm]
    change _ = ‖x n - t.subtype (p (x n))‖
    rw [he]
    rfl
  rw [heq]
  exact (hn' _ (hx n)).trans_lt ((mul_lt_mul_of_pos_left
    (show ‖x n‖ < 2 * ‖u‖ + 1 by linarith) hδ).trans_eq (div_mul_cancel₀ ε (by positivity)))

end ATG.Cancellation.Moving
