module

public import ATG.A.RadicalNorm
public import ATG.A.ProbeSeries

/-! A universal, explicitly specified real probe. -/

@[expose] public section
noncomputable section
namespace ATG.A
open Finset Filter

theorem probe_lipschitz (S : Finset ℝ) (m : ℝ → ℝ)
    (hs : ∀ t ∈ S, 0 < t ∧ t ≤ 1) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |(∑ t ∈ S, m t * t ^ y) - ∑ t ∈ S, m t * t ^ x| ≤
      (∑ t ∈ S, |m t * Real.log t|) * |y - x| := by
  let f := fun s : ℝ => ∑ t ∈ S, m t * t ^ s
  let g := fun s : ℝ => ∑ t ∈ S, m t * Real.log t * t ^ s
  have hd (s : ℝ) : HasDerivAt f (g s) s := by
    apply HasDerivAt.fun_sum
    intro t ht
    have h := (((hasDerivAt_id' s).const_mul (Real.log t)).exp).const_mul (m t)
    simp only [mul_one,← Real.rpow_def_of_pos (hs t ht).1] at h
    convert h using 1
    ring
  have hb (s : ℝ) (hs' : 0 ≤ s) : ‖g s‖ ≤ ∑ t ∈ S, |m t * Real.log t| := by
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro t ht
    obtain ⟨h₁,h₂⟩ := hs t ht
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.rpow_pos_of_pos h₁ _)]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.rpow_le_one h₁.le h₂ hs')
  exact (convex_Ici (𝕜 := ℝ) 0).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (hd s).hasDerivWithinAt) hb hx hy

theorem exponential_dominates (A C : ℝ) (hc : 1 ≤ C) (b : ℕ) :
    ∀ᶠ q : ℕ in atTop, A * C ^ (q^b-1) < (2:ℝ)^(2^q) := by
  obtain ⟨d,hd⟩ := pow_unbounded_of_one_lt (max A C) (by norm_num : (1:ℝ) < 2)
  have h := ((tendsto_pow_const_div_const_pow_of_one_lt b
    (by norm_num : (1:ℝ) < 2)).const_mul (d:ℝ)).eventually
      (gt_mem_nhds (by simp : (d:ℝ) * 0 < 1))
  filter_upwards [h,eventually_gt_atTop (0:ℕ)] with q hh hq
  have he : d * q^b < 2^q := by
    rw [← mul_div_assoc,div_lt_one (by positivity)] at hh
    exact_mod_cast hh
  refine lt_of_le_of_lt (mul_le_mul ((le_max_left _ _).trans hd.le)
    (pow_le_pow_left₀ (zero_le_one.trans hc) ((le_max_right _ _).trans hd.le) _)
    (by positivity) (by positivity)) ?_
  rw [← pow_succ',Nat.sub_add_cancel (by positivity : 0 < q^b),← pow_mul]
  exact pow_right_strictMono₀ (by norm_num : (1:ℝ) < 2) he

theorem explicit_probe (S : Finset ℝ) (c : ℝ → ℤ) (hn : S.Nonempty)
    (hd : ∀ t ∈ S, 0 < t ∧ t ≤ 1 ∧ c t ≠ 0 ∧ ∃ r : ℤ, (c t:ℝ) * t = r) :
    ∑ t ∈ S, (c t:ℝ) * t ^ explicitProbe ≠ 0 := by
  intro he
  let D := fun s : ℝ => ∑ t ∈ S, (c t:ℝ) * t ^ s
  let A := ∑ t ∈ S, |(c t:ℝ) * Real.log t|
  let C := 1 + ∑ t ∈ S, |(c t:ℝ)|
  have ha : 0 ≤ A := by unfold A; positivity
  have hc : 1 ≤ C := le_add_of_nonneg_right (by positivity)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (exponential_dominates (A*2) C hc S.card)
  have hz (n : ℕ) (h : N ≤ n) : D (probePartial n) = 0 := by
    obtain ⟨p,hp,heq⟩ := partial_numerator n
    by_contra hne
    have hlo : 1 ≤ |D (probePartial n)| * C ^ (probeDen n ^ S.card - 1) := by
      rw [heq] at hne ⊢
      exact rational_norm_bound (probe_den_pos n) hp S c hd hne
    have hlim := hN _ (h.trans (probe_den_mono.id_le n))
    have hu := probe_lipschitz S (fun t => (c t:ℝ))
      (fun t ht => ⟨(hd t ht).1,(hd t ht).2.1⟩) explicit_probe_mem.1.le (partial_bounds n).1
    rw [he,sub_zero,abs_sub_comm (probePartial n),abs_of_nonneg
      (sub_nonneg.mpr (partial_bounds n).2.1)] at hu
    have h₁ : |D (probePartial n)| ≤ A * (2 * probeTerm (n+1)) :=
      hu.trans (mul_le_mul_of_nonneg_left (partial_bounds n).2.2 ha)
    have h₂ := hlo.trans (mul_le_mul_of_nonneg_right h₁ (by positivity))
    have h₃ : 1 ≤ A * 2 * C ^ (probeDen n ^ S.card - 1) / (probeDen (n+1):ℝ) := by
      unfold probeTerm at h₂
      exact h₂.trans_eq (by ring)
    rw [one_le_div (by exact_mod_cast probe_den_pos _),probeDen] at h₃
    push_cast at h₃
    exact hlim.not_ge h₃
  let f := fun n => probePartial (N+n)
  have hf : Function.Injective f := fun _ _ h => Nat.add_left_cancel (partial_mono.injective h)
  obtain ⟨t,ht⟩ := hn
  have hx := distinct_zeros S ((range S.card).image f) (fun t => (c t:ℝ))
    (fun t ht => (hd t ht).1) ⟨t,ht,by exact_mod_cast (hd t ht).2.2.1⟩
    (by
      intro s hs
      obtain ⟨i,_,rfl⟩ := mem_image.mp hs
      exact hz _ (Nat.le_add_right N i))
  rw [card_image_of_injective _ hf,card_range] at hx
  exact lt_irrefl _ hx

end ATG.A
