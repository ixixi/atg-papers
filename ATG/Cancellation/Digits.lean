module

public import ATG.Cancellation.Basic
public import Mathlib.LinearAlgebra.PiTensorProduct.Finite
public import Mathlib.LinearAlgebra.PiTensorProduct.Generators
public import Mathlib.LinearAlgebra.PiTensorProduct.Dual
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Tactic.FinCases

/-! Words in a product of finite configurations on projective lines. -/

@[expose] public section

noncomputable section

namespace ATG.Cancellation

open PiTensorProduct Function

abbrev Plane := Fin 2 → ℂ
abbrev WordSpace (D : Type) := PiTensorProduct ℂ (fun _ : D ↦ Plane)

variable {D : Type} {J : D → Type}

/-- The letters at each position form a simple projective line configuration
with at least three points. -/
def Digits [∀ i, Fintype (J i)] (X : ∀ i, J i → Plane) : Prop :=
  ∀ i, Simple (X i) ∧ 3 ≤ Fintype.card (J i)

/-- The column of a word is the pure tensor of its letters. -/
def words (X : ∀ i, J i → Plane) (a : ∀ i, J i) : WordSpace D :=
  PiTensorProduct.tprod ℂ (fun i ↦ X i (a i))

/-- The map inserting a vector at a chosen digit. -/
def insertDigit [DecidableEq D] (X : ∀ i, J i → Plane) (a : ∀ i, J i) (i : D) :
    Plane →ₗ[ℂ] WordSpace D :=
  (PiTensorProduct.tprod ℂ (s := fun _ : D ↦ Plane)).toLinearMap (fun k ↦ X k (a k)) i

theorem insertDigit_letter [DecidableEq D] (X : ∀ i, J i → Plane)
    (a : ∀ i, J i) (i : D) (u : J i) :
    insertDigit X a i (X i u) = words X (update a i u) := by
  unfold insertDigit words
  rw [MultilinearMap.toLinearMap_apply]
  congr 1
  funext j
  by_cases h : j = i
  · subst j
    simp
  · simp [h]

theorem plane_pair {L : Type} {x : L → Plane} (hx : Simple x) {a b : L} (hab : a ≠ b) :
    Submodule.span ℂ ({x a, x b} : Set Plane) = ⊤ := by
  have hli : LinearIndependent ℂ ![x a, x b] := linearIndependent_fin2.mpr
    ⟨hx.1 b, fun c ↦ (hx.2 a b hab c).symm⟩
  have hs := hli.span_eq_top_of_card_eq_finrank (Module.finrank_fintype_fun_eq_card ℂ).symm
  have eq : Set.range (![x a, x b] : Fin 2 → Plane) = {x a, x b} := by
    ext z
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp
    · rintro (rfl | hz)
      · exact ⟨0, rfl⟩
      · exact ⟨1, hz.symm⟩
  rwa [eq] at hs

theorem third_letter {L : Type} [Fintype L] (h : 3 ≤ Fintype.card L) (a b : L) :
    ∃ c, c ≠ a ∧ c ≠ b := by
  classical
  have small : ({a, b} : Finset L).card ≤ 2 :=
    (Finset.card_insert_le _ _).trans (by simp)
  have lt : ({a, b} : Finset L).card < (Finset.univ : Finset L).card := by
    rw [Finset.card_univ]
    exact lt_of_le_of_lt small (lt_of_lt_of_le (by decide : 2 < 3) h)
  obtain ⟨c, _, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card lt
  exact ⟨c, by simpa using hc⟩

theorem letters_span {L : Type} [Fintype L] {x : L → Plane}
    (hx : Simple x) (h : 3 ≤ Fintype.card L) : Submodule.span ℂ (Set.range x) = ⊤ := by
  obtain ⟨a⟩ := Fintype.card_pos_iff.mp (lt_of_lt_of_le (by decide : 0 < 3) h)
  obtain ⟨b, hb, _⟩ := third_letter h a a
  apply top_unique
  rw [← plane_pair hx hb]
  exact Submodule.span_mono (Set.insert_subset (Set.mem_range_self b)
    (Set.singleton_subset_iff.mpr (Set.mem_range_self a)))

theorem words_span [Finite D] [∀ i, Fintype (J i)] {X : ∀ i, J i → Plane}
    (hx : Digits X) : Submodule.span ℂ (Set.range (words X)) = ⊤ :=
  PiTensorProduct.submodule_span_eq_top (g := fun ⦃i⦄ ↦ X i)
    (fun i ↦ letters_span (hx i).1 (hx i).2)

end ATG.Cancellation
