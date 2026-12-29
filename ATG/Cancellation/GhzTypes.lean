module

public import ATG.Cancellation.Basic

/-! The pairing problem on a list of three-part blocks. -/

@[expose] public section

namespace ATG.Cancellation.GHZ

/-- Each block gives two circuits. One has the length of a chosen part. -/
def Packing {J K : Type} (l : J → Fin 3 → ℕ) (n : K → ℕ) : Prop :=
  ∃ (p : J → Fin 3) (σ : J × Bool ≃ K),
    ∀ j b, n (σ (j,b)) = if b then l j (p j) else (∑ a, l j a) - l j (p j)

end ATG.Cancellation.GHZ
