module

public import ATG.Cancellation.LineCounts
public import Mathlib.LinearAlgebra.TensorProduct.Finiteness
public import ATG.Cancellation.Isomorphism

/-! Product equivalence and digit matching, with a common reindexing of the words. -/

@[expose] public section
noncomputable section
namespace ATG.Cancellation

open PiTensorProduct
open scoped Classical

variable {D : Type} {J K : D → Type} [Fintype D] [∀ i, Fintype (J i)] [∀ i, Fintype (K i)]
  {X : ∀ i, J i → Plane} {Y : ∀ i, K i → Plane}

omit [∀ i, Fintype (J i)] [∀ i, Fintype (K i)] in
theorem match_of_factors {p : Equiv.Perm D} (h : ∀ i, SameLine (X i) (Y (p i))) :
    ∃ σ e, Matches X Y σ e := by
  choose t g hg using h
  let σ : (∀ i, J i) ≃ (∀ i, K i) := Equiv.piCongr p t
  let r := PiTensorProduct.reindex ℂ (fun _ : D ↦ Plane) p
  refine ⟨σ, (PiTensorProduct.congr g).trans r, fun a ↦ ?_⟩
  choose c hc he using fun i ↦ hg i (a i)
  refine ⟨∏ i, c i, Finset.prod_ne_zero_iff.mpr (fun i _ ↦ hc i), ?_⟩
  have align (i) : t i (a i) = σ a (p i) := (Equiv.piCongr_apply_apply p t a i).symm
  unfold words
  rw [LinearEquiv.trans_apply, PiTensorProduct.congr_tprod]
  simp_rw [he, align]
  rw [MultilinearMap.map_smul_univ, map_smul]
  simp [r]
  congr 2
  funext i
  rw [p.apply_symm_apply]

theorem product_iff (hx : Digits X) (hy : Digits Y) (τ : (∀ i, J i) ≃ (∀ i, K i)) :
    ProjectiveEquiv (words X) (words Y ∘ τ) ↔
      ∃ p : Equiv.Perm D, ∀ i, SameLine (X i) (Y (p i)) := by
  constructor
  · rintro ⟨s, e, he⟩
    exact recover_factors hx hy (σ := s.trans τ) (e := e) he
  · rintro ⟨p, hp⟩
    obtain ⟨s, e, he⟩ := match_of_factors hp
    refine ⟨s.trans τ.symm, e, fun a ↦ ?_⟩
    simpa using he a

theorem words_reindex_simple {I : Type} (hy : Digits Y) (τ : I ≃ (∀ i, K i)) :
    Simple (words Y ∘ τ) :=
  ⟨fun _ ↦ (words_simple hy).1 _, fun _ _ h ↦ (words_simple hy).2 _ _ (τ.injective.ne h)⟩

theorem words_reindex_span {I : Type} (hy : Digits Y) (τ : I ≃ (∀ i, K i)) :
    Submodule.span ℂ (Set.range (words Y ∘ τ)) = ⊤ := by
  rw [Set.range_comp, Equiv.range_eq_univ, Set.image_univ]
  exact words_span hy

theorem product_local_iff {A B C : Type}
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [AddCommGroup C] [Module ℂ C] [FiniteDimensional ℂ C]
    {R : A →ₗ[ℂ] B →ₗ[ℂ] C} (hR : R ≠ 0)
    (hx : Digits X) (hy : Digits Y) (τ : (∀ i, J i) ≃ (∀ i, K i)) :
    LocalEquiv (A := (∀ i, J i) → A) (B := (∀ i, J i) → B)
      (C := TensorProduct ℂ (WordSpace D) C) (mixed (words X) R) (mixed (words Y ∘ τ) R) ↔
      ∃ p : Equiv.Perm D, ∀ i, SameLine (X i) (Y (p i)) :=
  (mixed_iff_projective (words_simple hx) (words_reindex_simple hy τ)
    (words_reindex_span hy τ) hR).trans (product_iff hx hy τ)

end ATG.Cancellation
