module

public import ATG.Cancellation.VectorTest

/-! Fibers are exactly the maximal lines containing three distinct words. -/

@[expose] public section
noncomputable section
namespace ATG.Cancellation

open Function

variable {D : Type} {J : D → Type}

/-- The fiber through a word with just the specified digit free. -/
def Axis (i : D) (a b : ∀ k, J k) : Prop := ∀ k, k ≠ i → b k = a k

theorem axis_update [DecidableEq D] (a : ∀ k, J k) (i : D) (u : J i) :
    Axis i a (update a i u) := fun _ hk ↦ update_of_ne hk _ _

theorem Axis.eq_update [DecidableEq D] {a b : ∀ k, J k} {i : D} (h : Axis i a b) :
    b = update a i (b i) := by
  funext k
  by_cases e : k = i
  · subst k; simp
  · simpa [e] using h k e

theorem Axis.ne {a b : ∀ k, J k} {i : D} (h : Axis i a b) (hab : a ≠ b) :
    a i ≠ b i := by
  intro he
  apply hab
  funext k
  by_cases e : k = i
  · subst k; exact he
  exact (h k e).symm

theorem Axis.unique {a b : ∀ k, J k} {i j : D} (hi : Axis i a b) (hj : Axis j a b)
    (hab : a ≠ b) : i = j := by
  by_contra h
  exact hi.ne hab (hj i h).symm

theorem choose_on_axis [∀ i, Fintype (J i)] {X : ∀ i, J i → Plane}
    (hx : Digits X) (a b : ∀ i, J i) (i : D) :
    ∃ c : ∀ i, J i, Axis i a c ∧ c ≠ a ∧ c ≠ b := by
  classical
  obtain ⟨u, hu, hv⟩ := third_letter (hx i).2 (a i) (b i)
  refine ⟨update a i u, axis_update a i u, fun e ↦ hu ?_, fun e ↦ hv ?_⟩
  · simpa using congrFun e i
  · simpa using congrFun e i

variable [Fintype D] [∀ i, Fintype (J i)] {X : ∀ i, J i → Plane}

def OnLine (X : ∀ i, J i → Plane) (a b c : ∀ i, J i) : Prop :=
  words X c ∈ Submodule.span ℂ ({words X a, words X b} : Set (WordSpace D))

theorem line_axis (hx : Digits X) {a b c : ∀ i, J i} (h : OnLine X a b c)
    (ha : c ≠ a) (hb : c ≠ b) : ∃ i, Axis i a b ∧ Axis i a c := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp ha
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hb
  have e := one_difference hx h hi hj
  subst j
  have ca : Axis i a c := fun k hk ↦ by
    by_contra hne
    exact hk (one_difference hx h hne hj)
  refine ⟨i, fun k hk ↦ ?_, ca⟩
  have cb : c k = b k := by
    by_contra hne
    exact hk (one_difference hx h hi hne).symm
  exact cb.symm.trans (ca k hk)

theorem line_iff_axis (hx : Digits X) {a b : ∀ i, J i} {i : D}
    (hi : Axis i a b) (hne : a ≠ b) (c : ∀ i, J i) : OnLine X a b c ↔ Axis i a c := by
  classical
  constructor
  · intro h
    by_cases ha : c = a
    · subst c; exact fun _ _ ↦ rfl
    by_cases hb : c = b
    · subst c; exact hi
    obtain ⟨j, hj, hc⟩ := line_axis hx h ha hb
    rw [hi.unique hj hne]
    exact hc
  · intro hc
    have mem : X i (c i) ∈ Submodule.span ℂ ({X i (a i), X i (b i)} : Set Plane) := by
      rw [plane_pair (hx i).1 (hi.ne hne)]
      exact Submodule.mem_top
    obtain ⟨r, s, e⟩ := Submodule.mem_span_pair.mp mem
    apply Submodule.mem_span_pair.mpr
    refine ⟨r, s, ?_⟩
    have he := congrArg (insertDigit X a i) e
    rw [map_add, map_smul, map_smul, insertDigit_letter, insertDigit_letter,
      insertDigit_letter, update_eq_self, ← hi.eq_update, ← hc.eq_update] at he
    exact he

end ATG.Cancellation
