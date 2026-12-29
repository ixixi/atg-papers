module

public import ATG.Cancellation.Probe
public import ATG.Cancellation.Triangular

/-! Cancellation of an arbitrary nonempty family of nonzero blocks. -/

@[expose] public section

noncomputable section

namespace ATG.Cancellation

open TensorProduct

variable {I J V C : Type} [Fintype I] [Fintype J]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup C] [Module ℂ C]

/-- Hitting every direction in a simple spanning configuration forces both
the label map and the linear map to be invertible. -/
theorem reaches_full {X Y : I → V} (hy : Simple Y)
    (hs : Submodule.span ℂ (Set.range Y) = ⊤)
    (b : I → I) (h : Reaches (X ∘ b) Y) : ProjectiveEquiv X Y := by
  obtain ⟨f, hf⟩ := h
  have onto : Function.Surjective f := by
    apply LinearMap.range_eq_top.mp
    apply top_unique
    rw [← hs, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    obtain ⟨c, hn, he⟩ := hf i
    exact ((LinearMap.range f).smul_mem_iff hn).mp ⟨_, he⟩
  have inj : Function.Injective b := by
    intro i j hij
    by_contra hne
    obtain ⟨c, hn, he⟩ := hf i
    obtain ⟨d, _, hd⟩ := hf j
    change f (X (b i)) = _ at he
    rw [hij] at he
    apply hy.2 i j hne (c⁻¹ * d)
    rw [mul_smul, ← hd]
    change Y i = c⁻¹ • f (X (b j))
    rw [he, inv_smul_smul₀ hn]
  let p := Equiv.ofBijective b ((Fintype.bijective_iff_injective_and_card b).mpr ⟨inj, rfl⟩)
  let e := LinearEquiv.ofBijective f ⟨LinearMap.injective_iff_surjective.mpr onto, onto⟩
  refine ⟨p.symm, e, fun i ↦ ?_⟩
  obtain ⟨c, hn, he⟩ := hf (p.symm i)
  change f (X (p (p.symm i))) = _ at he
  rw [p.apply_symm_apply] at he
  exact ⟨c, hn, he⟩

/-- Recover the original points from a common permutation of tensor-product
blocks. The auxiliary family may have repetitions and mixed dimensions. -/
theorem recover [Nonempty J] {X Y : I → V}
    (hx : ∀ i, X i ≠ 0) (hy : Simple Y)
    (hs : Submodule.span ℂ (Set.range Y) = ⊤)
    (U : J → Submodule ℂ C) (hu : ∀ j, U j ≠ ⊥)
    (e : V ⊗[ℂ] C ≃ₗ[ℂ] V ⊗[ℂ] C)
    (σ : Equiv.Perm (I × J))
    (he : ∀ p, ((U p.2).map (TensorProduct.mk ℂ V C (X p.1))).map e.toLinearMap =
      (U (σ p).2).map (TensorProduct.mk ℂ V C (Y (σ p).1))) :
    ProjectiveEquiv X Y := by
  classical
  obtain ⟨b, hb⟩ := recover_columns (weight U)
    (fun a : I → I ↦ X ∘ a) (fun a : I → I ↦ Y ∘ a)
    (fun _ ↦ weight_self U hu _) (fun _ ↦ weight_self U hu _) (weight_mono U)
    (invariant_totals hx hy.1 U e σ he) id
  exact reaches_full hy hs b (weight_reaches U hb)

end ATG.Cancellation
