module

public import ATG.Cancellation.Digits

/-! Product functionals separate the words of a grid and detect its lines. -/

@[expose] public section

noncomputable section

namespace ATG.Cancellation

open PiTensorProduct Function

theorem letter_test {L : Type} {x : L → Plane} (hx : Simple x) (a b : L) :
    ∃ l : Module.Dual ℂ Plane, l (x a) ≠ 0 ∧ (a ≠ b → l (x b) = 0) := by
  by_cases h : a = b
  · obtain ⟨l, hl⟩ := Module.Projective.exists_dual_ne_zero ℂ (hx.1 a)
    exact ⟨l, hl, fun h' ↦ (h' h).elim⟩
  have hn : x a ∉ Submodule.span ℂ ({x b} : Set Plane) := by
    rw [Submodule.mem_span_singleton]
    exact fun ⟨c, hc⟩ ↦ hx.2 a b h c hc.symm
  obtain ⟨l, hl, he⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
  refine ⟨l, hl, fun _ ↦ ?_⟩
  have hm : l (x b) ∈ (Submodule.span ℂ ({x b} : Set Plane)).map l :=
    ⟨_, Submodule.subset_span (Set.mem_singleton _), rfl⟩
  rwa [he, Submodule.mem_bot] at hm

variable {D : Type} {J : D → Type} [Fintype D] [∀ i, Fintype (J i)]
  {X : ∀ i, J i → Plane}

/-- A product functional nonzero at a specified word and vanishing at
every word that matches one of the prescribed different letters. -/
theorem word_test (hx : Digits X) (a b : ∀ i, J i) :
    ∃ l : Module.Dual ℂ (WordSpace D), l (words X a) ≠ 0 ∧
      ∀ c : ∀ i, J i, ∀ i, a i ≠ b i → c i = b i → l (words X c) = 0 := by
  choose f hf hg using fun i ↦ letter_test (hx i).1 (a i) (b i)
  refine ⟨PiTensorProduct.dualDistrib (PiTensorProduct.tprod ℂ f), ?_, ?_⟩
  · rw [words, dualDistrib_apply]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hf i
  · intro c i h e
    rw [words, dualDistrib_apply]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [e]
    exact hg i h

theorem words_simple (hx : Digits X) : Simple (words X) := by
  constructor
  · intro a he
    obtain ⟨l, hl, _⟩ := word_test hx a a
    exact hl (by rw [he, map_zero])
  · intro a b h c e
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    obtain ⟨l, hl, hz⟩ := word_test hx a b
    exact hl (by rw [e, map_smul, hz b i hi rfl, smul_zero])

/-- If a third product point lies in the span of two others, the
differing positions relative to it must coincide. -/
theorem one_difference (hx : Digits X) {a b c : ∀ i, J i}
    (h : words X c ∈ Submodule.span ℂ ({words X a, words X b} : Set (WordSpace D)))
    {i j : D} (hia : c i ≠ a i) (hjb : c j ≠ b j) : i = j := by
  classical
  by_contra hij
  obtain ⟨l, hl, hz⟩ := word_test hx c (update a j (b j))
  have ha := hz a i (by simpa [hij] using hia) (by simp [hij])
  have hb := hz b j (by simpa using hjb) (by simp)
  obtain ⟨r, s, eq⟩ := Submodule.mem_span_pair.mp h
  apply hl
  rw [← eq, map_add, map_smul, map_smul, ha, hb, smul_zero, smul_zero, add_zero]

/-- Every insertion of one free digit is an injective linear map. -/
theorem insertDigit_injective [DecidableEq D] (hx : Digits X) (a : ∀ i, J i) (i : D) :
    Function.Injective (insertDigit X a i) := by
  apply LinearMap.ker_eq_bot.mp
  apply bot_unique
  intro v hv
  change insertDigit X a i v = 0 at hv
  change v = 0
  by_contra h
  let z := update (fun k ↦ X k (a k)) i v
  have hz (k) : z k ≠ 0 := by
    by_cases he : k = i
    · subst k
      simpa [z] using h
    simpa [z, he] using (hx k).1.1 (a k)
  choose f hf using fun k ↦ Module.Projective.exists_dual_ne_zero ℂ (hz k)
  let l : Module.Dual ℂ (WordSpace D) := PiTensorProduct.dualDistrib (PiTensorProduct.tprod ℂ f)
  have hn : l (PiTensorProduct.tprod ℂ z) ≠ 0 := by
    unfold l
    rw [dualDistrib_apply]
    exact Finset.prod_ne_zero_iff.mpr fun k _ ↦ hf k
  exact hn (by change l (insertDigit X a i v) = 0; rw [hv, map_zero])

end ATG.Cancellation
