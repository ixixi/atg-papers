module

public import ATG.B.Crown

/-! Uniform density in adjacent levels of the Boolean lattice. -/
@[expose] public section
namespace ATG.B.Dense

def Layers : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1/2 → ∃ c : ℝ, 0 < c ∧ ∃ D : ℕ, ∀ d k : ℕ, D ≤ d →
    δ*d ≤ k → (k:ℝ) ≤ (1-δ)*d → ∀ (n : ℕ) [NeZero n], 3 ≤ n →
      (n:ℝ) ≤ c * d.choose k → Crown.Design n d k (d-k-1)

end ATG.B.Dense
