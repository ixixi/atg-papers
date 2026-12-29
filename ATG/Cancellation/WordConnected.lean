module

public import ATG.Cancellation.VectorTest
public import ATG.Cancellation.DegComponents

/-! Every diagonal endomorphism on the product configuration has a constant eigenvalue. -/

@[expose] public section
noncomputable section
namespace ATG.Cancellation

open Module Function

variable {D : Type} {J : D → Type} [Fintype D] [∀ i, Fintype (J i)]
  {X : ∀ i, J i → Plane} {w : (∀ i, J i) → ℂ}

/-- A third point on a line has the same eigenvalue as the first endpoint if it
differs from the other endpoint. -/
theorem word_eigenvalue (hx : Digits X) (hw : w ∈ lineAlgebra (words X))
    {a b c : ∀ i, J i} {i : D} (hcb : c i ≠ b i)
    (hm : words X c ∈ Submodule.span ℂ ({words X a, words X b} : Set (WordSpace D))) :
    w c = w a := by
  obtain ⟨f, hf⟩ := hw
  obtain ⟨l, hl, hz⟩ := word_test hx c b
  have hb := hz b i hcb rfl
  obtain ⟨r, s, he⟩ := Submodule.mem_span_pair.mp hm
  have ht : (l.comp f) (words X c) = w a • l (words X c) := by
    rw [← he, LinearMap.comp_apply, map_add, map_smul, map_smul, hf, hf]
    simp only [map_add, map_smul, hb, smul_zero, add_zero, smul_smul, mul_comm r]
  rw [LinearMap.comp_apply, hf, map_smul, smul_eq_mul, smul_eq_mul] at ht
  exact mul_right_cancel₀ hl ht

theorem word_update_equal [DecidableEq D] (hx : Digits X) (hw : w ∈ lineAlgebra (words X))
    (a : ∀ i, J i) (i : D) (u : J i) : w a = w (update a i u) := by
  by_cases hu : a i = u
  · rw [← hu, update_eq_self]
  obtain ⟨v, hva, hvu⟩ := third_letter (hx i).2 (a i) u
  have hm : X i v ∈ Submodule.span ℂ ({X i (a i), X i u} : Set Plane) := by
    rw [plane_pair (hx i).1 hu]
    exact Submodule.mem_top
  obtain ⟨r, s, he⟩ := Submodule.mem_span_pair.mp hm
  have hwrd := congrArg (insertDigit X a i) he
  rw [map_add, map_smul, map_smul, insertDigit_letter, insertDigit_letter, insertDigit_letter,
    update_eq_self] at hwrd
  have h1 : update a i v i ≠ update a i u i := by simpa using hvu
  have h2 : update a i v i ≠ a i := by simpa using hva
  have ha := word_eigenvalue hx hw (a := a) h1 (Submodule.mem_span_pair.mpr ⟨r, s, hwrd⟩)
  have hb := word_eigenvalue hx hw (a := update a i u) h2
    (Submodule.mem_span_pair.mpr ⟨s, r, (add_comm _ _).trans hwrd⟩)
  exact ha.symm.trans hb

theorem word_constant (hx : Digits X) (hw : w ∈ lineAlgebra (words X))
    (a b : ∀ i, J i) : w a = w b := by
  classical
  suffices h : ∀ s : Finset D, ∀ t : ∀ i, J i, (∀ j ∉ s, t j = b j) → w t = w b from
    h Finset.univ a (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro t ht
    have he : t = b := funext fun j => ht j (by simp)
    rw [he]
  | @insert i s _ ih =>
    intro t ht
    refine (word_update_equal hx hw t i (b i)).trans (ih _ ?_)
    intro j hj
    by_cases he : j = i
    · subst j
      rw [update_self]
    · rw [update_of_ne he]
      exact ht j (by simp [he, hj])

theorem words_connected_reindex {I : Type} (hx : Digits X) (τ : I ≃ (∀ i, J i)) :
    finrank ℂ (lineAlgebra (words X ∘ τ)) = 1 := by
  classical
  have hn (i : D) : Nonempty (J i) :=
    Fintype.card_pos_iff.mp (lt_of_lt_of_le (by decide : 0 < 3) (hx i).2)
  let a : I := τ.symm (fun i => Classical.choice (hn i))
  have hspan : lineAlgebra (words X ∘ τ) = Submodule.span ℂ ({1} : Set (I → ℂ)) := by
    refine le_antisymm ?_ ((Submodule.span_singleton_le_iff_mem ..).mpr (lineAlgebra_one _))
    intro c hc
    obtain ⟨f, hf⟩ := hc
    have hc' : c ∘ τ.symm ∈ lineAlgebra (words X) := by
      exact ⟨f, fun b => by simpa using hf (τ.symm b)⟩
    refine Submodule.mem_span_singleton.mpr ⟨c a, ?_⟩
    funext j
    simpa using word_constant hx hc' (τ a) (τ j)
  rw [hspan]
  exact finrank_span_singleton (fun h => one_ne_zero (congrFun h a : (1 : ℂ) = 0))

theorem words_connected (hx : Digits X) : finrank ℂ (lineAlgebra (words X)) = 1 :=
  words_connected_reindex hx (Equiv.refl _)

end ATG.Cancellation
