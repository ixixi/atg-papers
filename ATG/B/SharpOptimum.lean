module

public import ATG.B.Sharp

/-! Uniqueness of the budget optimizer and the transition at the unrestricted density. -/
@[expose] public section
noncomputable section
namespace ATG.B.Sharp
open Real Filter Atoms Crown Scale

variable (P : Law) {p q c r u : ℝ}

theorem strict_tangent (r : ℝ) (hp : 0 < p) (hq : p < 1) (hne : p ≠ Scale.tilt P r) :
    binEntropy p + r * cost P p < log (Z P r) := by
  have ht := tilt_pos P r
  have h := mul_lt_mul_of_pos_left (log_lt_sub_one_of_pos (div_pos ht hp)
    (by rw [Ne,div_eq_iff hp.ne',one_mul]; exact hne.symm)) hp
  have hl := tangent (sub_pos.mpr hq) (sub_pos.mpr (tilt_lt P r))
  rw [log_div ht.ne' hp.ne',(log_tilt P r).1,mul_sub p (_ / p),mul_div_cancel₀ _ hp.ne'] at h
  rw [(log_tilt P r).2] at hl
  rw [entropy,cost]
  linarith only [h,hl]

theorem optimal_iff (hc : 0 < c) (hr : tight P c r) (hp : p ∈ admissible c) :
    power P p = exponent P c r ↔ p = Scale.tilt P r := by
  refine ⟨fun h => ?_,fun he => he ▸ dual_eq P hc hr⟩
  by_contra hne
  have h₁ := strict_tangent P r hp.1 hp.2.1 hne
  have h₂ := mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp hp.2.2) (log_nonneg hr.2.1)
  unfold power exponent at h
  have he := (div_eq_div_iff (binEntropy_pos hp.1 hp.2.1).ne' hr.1.ne').mp
    (add_left_cancel h)
  linarith only [h₁,h₂,he]

theorem tight_unique (hc : 1/log 2 < c) (hr : tight P c r) (hu : tight P c u) : r = u := by
  have hl := log_pos (show (1:ℝ)<2 by norm_num)
  have hc' := (show 0 < 1/log 2 by positivity).trans hc
  have h := (maximizer P hc' hr).unique (maximizer P hc' hu)
  have hp := (optimal_iff P hc' hu hr.2.2.1).mp ((dual_eq P hc' hr).trans h)
  by_cases he : Scale.tilt P r = 2⁻¹
  · have hne : binEntropy (Scale.tilt P r) ≠ 1/c := by
      rw [he,binEntropy_two_inv]
      exact ((one_div_lt hl hc').mp hc).ne'
    have hne' : binEntropy (Scale.tilt P u) ≠ 1/c := by rwa [← hp]
    exact (Zanti P).injective ((hr.2.2.2.resolve_right hne).trans (hu.2.2.2.resolve_right hne').symm)
  have hne := slope_ne (tilt_pos P r) (tilt_lt P r) he
  have h₁ : slope (Scale.tilt P r) = r * (log P.y - log P.x) := by
    rw [slope,(log_tilt P r).1,(log_tilt P r).2]; ring
  have h₂ : slope (Scale.tilt P r) = u * (log P.y - log P.x) := by
    rw [hp,slope,(log_tilt P u).1,(log_tilt P u).2]; ring
  rw [h₁] at hne
  exact mul_right_cancel₀ (right_ne_zero_of_mul hne) (h₁.symm.trans h₂)

theorem transition (hc : 1/log 2 < c) :
    ∃! r, tight P c r ∧
      ((1/c ≤ binEntropy (Scale.tilt P (rho P)) ∧ r = rho P) ∨
       (binEntropy (Scale.tilt P (rho P)) < 1/c ∧ r < rho P ∧
        binEntropy (Scale.tilt P r) = 1/c)) := by
  obtain ⟨r,hr⟩ := tight_exists P hc
  refine ⟨r,⟨hr,?_⟩,fun u h => tight_unique P hc h.1 hr⟩
  rcases le_or_gt (1/c) (binEntropy (Scale.tilt P (rho P))) with he|he
  · exact Or.inl ⟨he,tight_unique P hc hr
      ⟨(root P).1,(root P).2.2.ge,⟨tilt_pos P _,tilt_lt P _,he⟩,Or.inl (root P).2.2⟩⟩
  have hne : r ≠ rho P := by
    intro h
    exact he.not_ge (h ▸ hr.2.2.1.2.2)
  have hlt : r < rho P := lt_of_le_of_ne ((Zanti P).le_iff_ge.mp
    ((root P).2.2.le.trans hr.2.1)) hne
  exact Or.inr ⟨he,hlt,hr.2.2.2.resolve_left (fun h =>
    hne ((Zanti P).injective (h.trans (root P).2.2.symm)))⟩

theorem strict_loss (hc : 0 < c) (hr : tight P c r)
    (h : binEntropy (Scale.tilt P (rho P)) < 1/c) :
    exponent P c r < rate P := by
  have hp := hr.2.2.1
  have hne : Scale.tilt P r ≠ Scale.tilt P (rho P) := fun he => h.not_ge (he ▸ hp.2.2)
  have hh := strict_tangent P (rho P) hp.1 hp.2.1 hne
  rw [(root P).2.2,log_one] at hh
  rw [← dual_eq P hc hr,power,rate,sub_eq_add_neg]
  apply add_lt_add_right
  rw [← neg_div,div_lt_div_iff₀ (binEntropy_pos hp.1 hp.2.1) (root P).1]
  linarith only [hh]

theorem floor_cap {n : ℕ} (h : 0 ≤ c * L n) :
    capped P c n = upTo P n ⌊c * L n⌋₊ := by
  simp only [upTo,capped,Nat.le_floor_iff h]

open scoped Topology in
theorem budget_limit (hc : 1/log 2 < c) (hr : tight P c r) :
    Tendsto (fun n => log (capped P c n) / L n) atTop (𝓝 (exponent P c r)) := by
  obtain ⟨v,h,_,hv⟩ := constrained P hc
  have hc' := (one_div_pos.mpr (log_pos (by norm_num : (1:ℝ)<2))).trans hc
  rwa [← h.unique (maximizer P hc' hr)]

end ATG.B.Sharp
