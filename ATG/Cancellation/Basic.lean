module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Associator

/-! Finite lists of representatives of projective points. -/

@[expose] public section

noncomputable section

namespace ATG.Cancellation

variable (𝕜 : Type) [Field 𝕜]
variable {I V : Type} [AddCommGroup V] [Module 𝕜 V]

/-- The columns are nonzero and have distinct projective directions. -/
def SimpleOver (X : I → V) : Prop :=
  (∀ i, X i ≠ 0) ∧ ∀ i j, i ≠ j → ∀ c : 𝕜, X i ≠ c • X j

/-- Unordered projective equivalence, with all rescalings explicit. -/
def ProjectiveEquivOver (X Y : I → V) : Prop :=
  ∃ (σ : Equiv.Perm I) (e : V ≃ₗ[𝕜] V), ∀ i, ∃ c : 𝕜, c ≠ 0 ∧ e (X i) = c • Y (σ i)

/-- Complex simple configurations. -/
abbrev Simple {W : Type} [AddCommGroup W] [Module ℂ W] (X : I → W) : Prop :=
  SimpleOver ℂ X

/-- Complex projective equivalence. -/
abbrev ProjectiveEquiv {W : Type} [AddCommGroup W] [Module ℂ W] (X Y : I → W) : Prop :=
  ProjectiveEquivOver ℂ X Y

end ATG.Cancellation
