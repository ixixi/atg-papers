module

public import ATG.Cancellation.Product
public import ATG.Cancellation.WordConnected
public import ATG.Cancellation.Degeneration

/-! Product configurations classify catalytic one-term limits. -/

@[expose] public section
noncomputable section
namespace ATG.Cancellation

open PiTensorProduct
open scoped Classical

variable {D : Type} {J K : D → Type} [Fintype D] [∀ i, Fintype (J i)] [∀ i, Fintype (K i)]
  {X : ∀ i, J i → Plane} {Y : ∀ i, K i → Plane}

theorem product_degeneration_iff {A B C : Type}
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [AddCommGroup C] [Module ℂ C] [FiniteDimensional ℂ C]
    {R : A →ₗ[ℂ] B →ₗ[ℂ] C} (hR : R ≠ 0)
    (hx : Digits X) (hy : Digits Y) (τ : (∀ i, J i) ≃ (∀ i, K i)) :
    Degenerates (A := (∀ i, J i) → A) (B := (∀ i, J i) → B)
      (C := TensorProduct ℂ (WordSpace D) C) (mixed (words X) R) (mixed (words Y ∘ τ) R) ↔
      ∃ p : Equiv.Perm D, ∀ i, SameLine (X i) (Y (p i)) :=
  (degeneration_iff_projective (words_simple hx) (words_reindex_simple hy τ)
    (words_span hx) (words_reindex_span hy τ)
    ((words_connected hx).trans (words_connected_reindex hy τ).symm) hR).trans (product_iff hx hy τ)

end ATG.Cancellation
