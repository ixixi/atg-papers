module

public import ATG.Cancellation.ProductDegeneration
public import ATG.Cancellation.Bare

/-! Maximal collinear subsets and the projective types counted by the digit formula. -/

@[expose] public section
noncomputable section
namespace ATG.Cancellation

open Function Finset
open scoped Classical

variable {D : Type} {J K : D → Type}
  {X : ∀ i, J i → Plane} {Y : ∀ i, K i → Plane}

/-- Every two distinct points of the set span all its remaining points. -/
def CollinearWords (X : ∀ i, J i → Plane) (s : (∀ i, J i) → Prop) : Prop :=
  ∀ a b c, s a → s b → s c → a ≠ b → OnLine X a b c

def MaximalWordLine (X : ∀ i, J i → Plane) (s : (∀ i, J i) → Prop) : Prop :=
  CollinearWords X s ∧ (∃ a b c, s a ∧ s b ∧ s c ∧ a ≠ b ∧ c ≠ a ∧ c ≠ b) ∧
    ∀ t, CollinearWords X t → (∀ a, s a → t a) → ∀ a, t a → s a

/-- The displayed points of a line are obtained from the given list by
one injective linear map and independent nonzero scalings. -/
def WordLineType (X : ∀ i, J i → Plane) (s : (∀ i, J i) → Prop)
    {L : Type} (y : L → Plane) : Prop :=
  ∃ (t : L ≃ Subtype s) (E : Plane →ₗ[ℂ] WordSpace D), Injective E ∧
    ∀ l, ∃ r : ℂ, r ≠ 0 ∧ E (y l) = r • words X (t l).val

def axisEquiv (a : ∀ i, J i) (i : D) : J i ≃ Subtype (Axis i a) where
  toFun u := ⟨update a i u,axis_update a i u⟩
  invFun z := z.val i
  left_inv _ := update_self _ _ _
  right_inv z := Subtype.ext z.property.eq_update.symm

variable [Fintype D] [∀ i, Fintype (J i)]

theorem axis_collinear (hx : Digits X) (a : ∀ i, J i) (i : D) :
    CollinearWords X (Axis i a) := by
  intro u v w hu hv hw hne
  have huv : Axis i u v := fun j hj => (hv j hj).trans (hu j hj).symm
  exact (line_iff_axis hx huv hne w).mpr fun j hj => (hw j hj).trans (hu j hj).symm

theorem maximal_word_line_iff (hx : Digits X) (s : (∀ i, J i) → Prop) :
    MaximalWordLine X s ↔ ∃ i a, s = Axis i a := by
  constructor
  · rintro ⟨hc,⟨a,b,c,ha,hb,hd,hab,hca,hcb⟩,hm⟩
    obtain ⟨i,hi,_⟩ := line_axis hx (hc a b c ha hb hd hab) hca hcb
    have sub (d) (he : s d) : Axis i a d :=
      (line_iff_axis hx hi hab d).mp (hc a b d ha hb he hab)
    exact ⟨i,a,funext fun d => propext ⟨sub d,hm _ (axis_collinear hx a i) sub d⟩⟩
  · rintro ⟨i,a,rfl⟩
    obtain ⟨b,hb,hba,_⟩ := choose_on_axis hx a a i
    obtain ⟨c,hc,hca,hcb⟩ := choose_on_axis hx a b i
    have ha : Axis i a a := fun _ _ => rfl
    refine ⟨axis_collinear hx a i,⟨a,b,c,ha,hb,hc,hba.symm,hca,hcb⟩,?_⟩
    intro t ht sub d hd
    exact (line_iff_axis hx hb hba.symm d).mp (ht a b d (sub a ha) (sub b hb) hd hba.symm)

theorem axis_type_iff (hx : Digits X) (a : ∀ i, J i) (i : D)
    {L : Type} (y : L → Plane) :
    WordLineType X (Axis i a) y ↔ SameLine (X i) y := by
  let F := insertDigit X a i
  have hF : Injective F := insertDigit_injective hx a i
  have coord (u : J i) : F (X i u) = words X (axisEquiv a i u).val :=
    insertDigit_letter X a i u
  constructor
  · rintro ⟨t,E,_,h⟩
    let e := t.trans (axisEquiv a i).symm
    let g := F.leftInverse.comp E
    have hg (v : L) : ∃ r : ℂ, r ≠ 0 ∧ g (y v) = r • X i (e v) := by
      obtain ⟨r,hr,hv⟩ := h v
      have he : axisEquiv a i (e v) = t v := (axisEquiv a i).apply_symm_apply _
      rw [← he, ← coord] at hv
      exact ⟨r,hr,by rw [show g (y v) = F.leftInverse (E (y v)) from rfl,hv,map_smul,
        LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr hF)]⟩
    have onto : Surjective g := by
      apply LinearMap.range_eq_top.mp
      apply top_unique
      rw [← letters_span (hx i).1 (hx i).2,Submodule.span_le]
      rintro _ ⟨u,rfl⟩
      obtain ⟨v,rfl⟩ := e.surjective u
      obtain ⟨r,hr,he⟩ := hg v
      exact ((LinearMap.range g).smul_mem_iff hr).mp ⟨_,he⟩
    let f := LinearEquiv.ofBijective g ⟨LinearMap.injective_iff_surjective.mpr onto,onto⟩
    refine ⟨e.symm,f.symm,fun u => ?_⟩
    obtain ⟨r,hr,he⟩ := hg (e.symm u)
    rw [e.apply_symm_apply] at he
    refine ⟨r⁻¹,inv_ne_zero hr,f.symm_apply_eq.mpr ?_⟩
    change X i u = g (r⁻¹ • _)
    rw [map_smul,he,inv_smul_smul₀ hr]
  · rintro ⟨t,g,h⟩
    refine ⟨t.symm.trans (axisEquiv a i), F.comp g.symm.toLinearMap,
      hF.comp g.symm.injective,fun v => ?_⟩
    obtain ⟨r,hr,hv⟩ := h (t.symm v)
    rw [t.apply_symm_apply] at hv
    have he : g.symm (y v) = r⁻¹ • X i (t.symm v) :=
      g.symm_apply_eq.mpr (by rw [map_smul,hv,inv_smul_smul₀ hr])
    refine ⟨r⁻¹,inv_ne_zero hr,?_⟩
    change F (g.symm (y v)) = r⁻¹ • words X (axisEquiv a i (t.symm v)).val
    rw [he,map_smul,coord]

/-- Count precisely the maximal lines of the prescribed type, irrespective
of the cardinalities of the remaining alphabets. -/
theorem typed_lines (hx : Digits X) {L : Type} [Fintype L] (y : L → Plane) :
    ∃ lines : Finset ((∀ i, J i) → Prop),
      (∀ l, l ∈ lines ↔ MaximalWordLine X l ∧ WordLineType X l y) ∧
      lines.card * Fintype.card L / Fintype.card (∀ i, J i) =
        (univ.filter fun i => SameLine (X i) y).card := by
  let s := univ.filter fun i => SameLine (X i) y
  let t := s ×ˢ (univ : Finset (∀ i, J i))
  refine ⟨t.image (fun p => Axis p.1 p.2),?_,digit_multiplicity hx y⟩
  intro l
  constructor
  · intro h
    obtain ⟨⟨i,a⟩,ha,rfl⟩ := mem_image.mp h
    exact ⟨(maximal_word_line_iff hx _).mpr ⟨i,a,rfl⟩,
      (axis_type_iff hx a i y).mpr (mem_filter.mp (mem_product.mp ha).1).2⟩
  · rintro ⟨h,ht⟩
    obtain ⟨i,a,rfl⟩ := (maximal_word_line_iff hx _).mp h
    exact mem_image.mpr ⟨(i,a),mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,
      (axis_type_iff hx a i y).mp ht⟩,mem_univ _⟩,rfl⟩

theorem product_bare_iff [∀ i, Fintype (K i)] (hx : Digits X) (hy : Digits Y)
    (τ : (∀ i, J i) ≃ (∀ i, K i)) :
    LocalEquiv (labelled (words X)) (labelled (words Y ∘ τ)) ↔
      ∃ p : Equiv.Perm D, ∀ i, SameLine (X i) (Y (p i)) :=
  (labelled_iff_projective (𝕜 := ℂ) (words_simple hx).1
    (words_reindex_simple hy τ).1).trans (product_iff hx hy τ)

end ATG.Cancellation
