module

public import ATG.E.Small2
public import ATG.E.Small3
public import ATG.E.Boundary

/-! Fixed alignments, independent of the number of shared labels. -/

@[expose] public section

namespace ATG.Projective
open Matrix

variable {K : Type*} [Field K] {D : Letter → Plane K}
variable {s t u v : Quad → ℕ} {h q p r a : ℕ}

theorem Depth.parallel (hs : Depth D h s t) (hu : Depth D h u v) :
    Depth D h (s+u) (t+v) := by
  induction hs generalizing u v with
  | zero a =>
    cases hu with
    | zero b => exact .zero (add_le_add a b)
  | step a _ ih =>
    cases hu with
    | step b d => exact .step (a.parallel b) (ih d)

theorem add_labels (hs : Depth D h (launch q) (goal4 p))
    (hu : Depth D h (launch r) (goal4 a)) :
    Depth D h (launch (q+r)) (goal4 (p+a)) := by
  rw [show launch (q+r) = launch q + launch r by ext; simp [launch,add_mul],
    show goal4 (p+a) = goal4 p + goal4 a by ext; simp [goal4,add_mul]]
  exact hs.parallel hu

theorem all_depth (hd : Six D) (hq : 2 ≤ q) :
    Depth D 7 (launch q) (goal4 q) := by
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    by_cases h₂ : q = 2
    · exact h₂ ▸ small2Depth hd
    by_cases h₃ : q = 3
    · exact h₃ ▸ (small3Depth hd).weaken (by decide : 5 ≤ 7)
    have hq' := add_labels (ih (q-2) (by omega) (by omega)) (small2Depth hd)
    rwa [Nat.sub_add_cancel hq] at hq'

variable {x y : Fin 4 → Plane K}

theorem all_exact (hx : Configuration x) (hy : Configuration y) (hne : ¬ Equivalent x y)
    (hq : 2 ≤ q) : ExactFour hx hy q q :=
  four_from_routine hx hy (all_depth (alphabet_six hx hy hne) hq).routine

theorem all_return (hx : Configuration x) (hy : Configuration y) (hne : ¬ Equivalent x y)
    (hq : 2 ≤ q) :
    (shared q : K →ₗ[K] Matrix (Fin q) (Fin q) K) ≠ 0 ∧
    ∃ A B : Bool → Matrix (Label q 4 4) (Label q 4 4) K,
      Returns (fun i => grid (fun _ : Fin 4 => align hx hy i ∘ x))
        (grid (fun _ : Fin 4 => y)) (shared q) (fun _ => LinearMap.id) A B := by
  obtain ⟨A,B,h⟩ := all_exact hx hy hne hq
  exact ⟨shared_nonzero (by omega), A, B, shared_return _ _ _ _ h⟩

end ATG.Projective
