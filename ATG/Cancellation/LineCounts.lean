module

public import ATG.Cancellation.AxisTransport

/-! Counting maximal projective lines with their digit types. -/

@[expose] public section
noncomputable section
namespace ATG.Cancellation

open Function Finset
open scoped Classical

variable {D : Type} {J : D → Type} [∀ i, Fintype (J i)] {X : ∀ i, J i → Plane}

theorem axes_eq (hx : Digits X) {i j : D} {a b : ∀ i, J i} :
    Axis i a = Axis j b ↔ i = j ∧ Axis i a b := by
  constructor
  · intro h
    have hj : Axis j b a := by rw [← h]; exact fun _ _ ↦ rfl
    obtain ⟨c, hc, ha, _⟩ := choose_on_axis hx a a i
    have hc' : Axis j b c := by rw [← h]; exact hc
    have hk : Axis j a c := fun k he ↦ (hc' k he).trans (hj k he).symm
    exact ⟨hc.unique hk ha.symm, by rw [h]; exact fun _ _ ↦ rfl⟩
  · rintro ⟨rfl, ha⟩
    funext c
    exact propext ⟨fun hc k h ↦ (hc k h).trans (ha k h).symm,
      fun hc k h ↦ (hc k h).trans (ha k h)⟩

variable [Fintype D]

/-- Each distinct fiber in a family of directions of common size k is
represented by exactly k pairs consisting of a direction and a base word. -/
theorem line_count (hx : Digits X) (s : Finset D) (k : ℕ)
    (hk : ∀ i ∈ s, Fintype.card (J i) = k) :
    let t := s ×ˢ (univ : Finset (∀ i, J i))
    (t.image (fun p ↦ Axis p.1 p.2)).card * k = s.card * Fintype.card (∀ i, J i) := by
  intro t
  let f : D × (∀ i, J i) → ((∀ i, J i) → Prop) := fun p ↦ Axis p.1 p.2
  have fibers (l) (hl : l ∈ t.image f) : (t.filter fun p ↦ f p = l).card = k := by
    obtain ⟨⟨i, a⟩, ha, rfl⟩ := mem_image.mp hl
    have hi : i ∈ s := (mem_product.mp ha).1
    rw [← hk i hi, ← card_univ]
    symm
    refine card_bij (fun u _ ↦ (i, update a i u)) ?_ ?_ ?_
    · intro u _
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hi, mem_univ _⟩,
        ((axes_eq hx).mpr ⟨rfl, axis_update _ _ _⟩).symm⟩
    · intro u _ v _ e
      simpa using congrFun (congrArg Prod.snd e) i
    · rintro ⟨j, b⟩ hb
      have eq : Axis j b = Axis i a := (mem_filter.mp hb).2
      obtain ⟨rfl, hab⟩ := (axes_eq hx).mp eq.symm
      exact ⟨b i, mem_univ _, Prod.ext rfl hab.eq_update.symm⟩
  calc
    _ = ∑ _l ∈ t.image f, k := by simp [f]
    _ = t.card := (sum_congr rfl (fun l hl ↦ (fibers l hl).symm)).trans
      (card_eq_sum_card_image f t).symm
    _ = _ := by simp [t]

/-- Recover a digit multiplicity from the number of maximal lines of that
projective type. Both sides allow digits of unrelated sizes elsewhere. -/
theorem digit_multiplicity (hx : Digits X) {L : Type} [Fintype L] (x : L → Plane) :
    let s := univ.filter fun i ↦ SameLine (X i) x
    let t := s ×ˢ (univ : Finset (∀ i, J i))
    (t.image (fun p ↦ Axis p.1 p.2)).card * Fintype.card L /
      Fintype.card (∀ i, J i) = s.card := by
  intro s t
  have hk (i) (hi : i ∈ s) : Fintype.card (J i) = Fintype.card L := by
    obtain ⟨τ, _, _⟩ := (mem_filter.mp hi).2
    exact Fintype.card_congr τ
  have non (i) : Nonempty (J i) :=
    Fintype.card_pos_iff.mp (lt_of_lt_of_le (by decide : 0 < 3) (hx i).2)
  have hm : 0 < Fintype.card (∀ i, J i) :=
    Fintype.card_pos_iff.mpr ⟨fun i ↦ Classical.choice (non i)⟩
  exact (congrArg (fun n ↦ n / Fintype.card (∀ i, J i))
    (line_count hx s _ hk)).trans (Nat.mul_div_cancel _ hm)

end ATG.Cancellation
