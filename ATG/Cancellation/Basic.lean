module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Associator

/-! Finite lists of representatives of projective points. -/

@[expose] public section

noncomputable section

namespace ATG.Cancellation

variable {I V : Type} [AddCommGroup V] [Module ℂ V]

/-- The columns are nonzero and have distinct projective directions. -/
def Simple (X : I → V) : Prop :=
  (∀ i, X i ≠ 0) ∧ ∀ i j, i ≠ j → ∀ c : ℂ, X i ≠ c • X j

/-- Unordered projective equivalence, with all rescalings explicit. -/
def ProjectiveEquiv (X Y : I → V) : Prop :=
  ∃ (σ : Equiv.Perm I) (e : V ≃ₗ[ℂ] V), ∀ i, ∃ c : ℂ, c ≠ 0 ∧ e (X i) = c • Y (σ i)

end ATG.Cancellation
