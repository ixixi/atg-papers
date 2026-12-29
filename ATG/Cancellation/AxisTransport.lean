module

public import ATG.Cancellation.Fibers

/-! A projective equivalence of grids matches the axes through a base word. -/

@[expose] public section
noncomputable section
namespace ATG.Cancellation

open Function

variable {D : Type} {J K : D → Type} [Fintype D] [∀ i, Fintype (J i)] [∀ i, Fintype (K i)]
  {X : ∀ i, J i → Plane} {Y : ∀ i, K i → Plane}
  {σ : (∀ i, J i) ≃ (∀ i, K i)} {e : WordSpace D ≃ₗ[ℂ] WordSpace D}

/-- An equivalence with possibly different alphabets on the two sides. -/
def Matches (X : ∀ i, J i → Plane) (Y : ∀ i, K i → Plane)
    (σ : (∀ i, J i) ≃ (∀ i, K i)) (e : WordSpace D ≃ₗ[ℂ] WordSpace D) : Prop :=
  ∀ a, ∃ r : ℂ, r ≠ 0 ∧ e (words X a) = r • words Y (σ a)

omit [Fintype D] [∀ i, Fintype (J i)] [∀ i, Fintype (K i)] in
theorem Matches.inverse (h : Matches X Y σ e) : Matches Y X σ.symm e.symm := by
  intro b
  obtain ⟨r, hr, he⟩ := h (σ.symm b)
  rw [σ.apply_symm_apply] at he
  refine ⟨r⁻¹, inv_ne_zero hr, e.symm_apply_eq.mpr ?_⟩
  rw [map_smul, he, inv_smul_smul₀ hr]

omit [Fintype D] [∀ i, Fintype (J i)] [∀ i, Fintype (K i)] in
theorem Matches.line (h : Matches X Y σ e) {a b c : ∀ i, J i} (hl : OnLine X a b c) :
    OnLine Y (σ a) (σ b) (σ c) := by
  obtain ⟨r, s, he⟩ := Submodule.mem_span_pair.mp hl
  obtain ⟨u, _, hu⟩ := h a
  obtain ⟨v, _, hv⟩ := h b
  obtain ⟨w, hw, hw'⟩ := h c
  have hg := congrArg e he
  rw [map_add, map_smul, map_smul, hu, hv, hw', smul_smul, smul_smul] at hg
  apply (Submodule.smul_mem_iff _ hw).mp
  exact Submodule.mem_span_pair.mpr ⟨_, _, hg⟩

theorem Matches.axis (hx : Digits X) (hy : Digits Y) (h : Matches X Y σ e)
    (a : ∀ i, J i) (i : D) :
    ∃ j : D, ∀ c, Axis i a c ↔ Axis j (σ a) (σ c) := by
  obtain ⟨b, hb, hba, _⟩ := choose_on_axis hx a a i
  obtain ⟨c, hc, hca, hcb⟩ := choose_on_axis hx a b i
  have ht := h.line ((line_iff_axis hx hb hba.symm c).mpr hc)
  obtain ⟨j, hj, _⟩ := line_axis hy ht (σ.injective.ne hca) (σ.injective.ne hcb)
  refine ⟨j, fun u ↦ ?_⟩
  rw [← line_iff_axis hx hb hba.symm, ← line_iff_axis hy hj (σ.injective.ne hba.symm)]
  exact ⟨h.line, fun hv ↦ by simpa using h.inverse.line hv⟩

theorem Matches.axes (hx : Digits X) (hy : Digits Y) (h : Matches X Y σ e)
    (a : ∀ i, J i) :
    ∃ p : Equiv.Perm D, ∀ i c, Axis i a c ↔ Axis (p i) (σ a) (σ c) := by
  choose f hf using fun i ↦ h.axis hx hy a i
  have hinj : Function.Injective f := by
    intro i j hfi
    obtain ⟨b, hb, hba, _⟩ := choose_on_axis hx a a i
    have hk := (hf i b).mp hb
    rw [hfi] at hk
    exact hb.unique ((hf j b).mpr hk) hba.symm
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, rfl⟩), hf⟩

/-- Two line configurations with possibly different alphabets. -/
def SameLine {L N : Type} (x : L → Plane) (y : N → Plane) : Prop :=
  ∃ (τ : L ≃ N) (g : Plane ≃ₗ[ℂ] Plane), ∀ u, ∃ r : ℂ, r ≠ 0 ∧ g (x u) = r • y (τ u)

omit [∀ i, Fintype (J i)] in
theorem Matches.factor (hy : Digits Y) (h : Matches X Y σ e) {a : ∀ i, J i} {i j : D}
    (hf : ∀ c, Axis i a c ↔ Axis j (σ a) (σ c)) : SameLine (X i) (Y j) := by
  classical
  let t : J i → K j := fun u ↦ σ (update a i u) j
  have ht (u) : σ (update a i u) = update (σ a) j (t u) :=
    ((hf _).mp (axis_update a i u)).eq_update
  have hinj : Function.Injective t := by
    intro u v he
    have h' := σ.injective ((ht u).trans (by rw [he, ← ht v]))
    simpa using congrFun h' i
  have hsur : Function.Surjective t := by
    intro v
    obtain ⟨c, hc⟩ := σ.surjective (update (σ a) j v)
    have ha := (hf c).mpr (by rw [hc]; exact axis_update _ _ _)
    exact ⟨c i, by unfold t; rw [← ha.eq_update, hc, update_self]⟩
  let g := (insertDigit Y (σ a) j).leftInverse.comp
    (e.toLinearMap.comp (insertDigit X a i))
  have prop (u) : ∃ r : ℂ, r ≠ 0 ∧ g (X i u) = r • Y j (t u) := by
    obtain ⟨r, hr, he⟩ := h (update a i u)
    refine ⟨r, hr, ?_⟩
    rw [ht, ← insertDigit_letter Y] at he
    unfold g
    rw [LinearMap.comp_apply, LinearMap.comp_apply, insertDigit_letter,
      LinearEquiv.coe_toLinearMap, he, map_smul, LinearMap.leftInverse_apply_of_inj
        (LinearMap.ker_eq_bot.mpr (insertDigit_injective hy _ _))]
  have onto : Function.Surjective g := by
    apply LinearMap.range_eq_top.mp
    apply top_unique
    rw [← letters_span (hy j).1 (hy j).2, Submodule.span_le]
    rintro _ ⟨v, rfl⟩
    obtain ⟨u, rfl⟩ := hsur v
    obtain ⟨r, hr, he⟩ := prop u
    exact ((LinearMap.range g).smul_mem_iff hr).mp ⟨_, he⟩
  exact ⟨Equiv.ofBijective t ⟨hinj, hsur⟩,
    LinearEquiv.ofBijective g ⟨LinearMap.injective_iff_surjective.mpr onto, onto⟩, prop⟩

theorem recover_factors (hx : Digits X) (hy : Digits Y) (h : Matches X Y σ e) :
    ∃ p : Equiv.Perm D, ∀ i, SameLine (X i) (Y (p i)) := by
  have non (i) : Nonempty (J i) :=
    Fintype.card_pos_iff.mp (lt_of_lt_of_le (by decide : 0 < 3) (hx i).2)
  let a := fun i ↦ Classical.choice (non i)
  obtain ⟨p, hp⟩ := h.axes hx hy a
  exact ⟨p, fun i ↦ h.factor hy (hp i)⟩

end ATG.Cancellation
