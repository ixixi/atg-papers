module

public import ATG.Cancellation.GhzLabel

/-! The images of the lifted projections determine the source labels. -/

@[expose] public section
noncomputable section
namespace ATG.Cancellation.Moving

open Module Filter
open scoped Topology TensorProduct

variable {I V A B C : Type} [Fintype I] [DecidableEq I]
  [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A] [Nontrivial A]
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [AddCommGroup C] [Module ℂ C] [AddCommGroup V] [Module ℂ V]
  {X : I → V} {R : A →ₗ[ℂ] B →ₗ[ℂ] C}
local notation "P" => Pair (I → A) (I → B)

theorem marked_image (hX : Simple X) (hR : Concise R)
    (hC : ∀ u, CentralProj R u → u = 0 ∨ u = LinearMap.id)
    (T : (I → A) →ₗ[ℂ] (I → B) →ₗ[ℂ] V ⊗[ℂ] C)
    (ht : LocalEquiv (mixed X R) T)
    (z : I → P) (hz : ∀ i, z i ∈ center T) (he : ∀ i, z i * z i = z i)
    (hn : ∀ i, (z i).1 ≠ 0) (ho : ∀ i j, i ≠ j → z i * z j = 0) :
    ∃ (σ : Equiv.Perm I) (f : End ℂ (V ⊗[ℂ] C)), ∀ i a b,
      ∃ w, f (X i ⊗ₜ[ℂ] w) = T ((z (σ i)).1 a) b := by
  obtain ⟨α,β,γ,hγ⟩ := ht
  let d := conjugate α β
  let p (i : I) := d.symm (z i)
  have hd (i : I) : conjugate α β (p i) = z i := d.apply_symm_apply _
  have hp (i : I) : p i ∈ center (mixed X R) :=
    (conjugate_center hγ _).mp (by rw [hd]; exact hz i)
  have hsq (i : I) : p i * p i = p i := by
    apply (conjugate α β).injective
    rw [conjugate_mul, hd, he]
  have hor (i j : I) (h : i ≠ j) : p i * p j = 0 := by
    apply (conjugate α β).injective
    rw [conjugate_mul, hd, hd, map_zero,ho i j h]
  have hne (i : I) : (p i).1 ≠ 0 := by
    intro hh
    apply hn i
    rw [← hd]
    apply ContinuousLinearMap.ext
    intro a
    change α ((p i).1 (α.symm a)) = 0
    simp [hh]
  obtain ⟨σ,hσ⟩ := matching hX hR hC p hp hsq hne hor
  refine ⟨σ,γ.toLinearMap,fun i a b => ?_⟩
  refine ⟨R (α.symm a i) (β.symm b i),?_⟩
  have hu : (z (σ i)).1 a = α (Pi.single i (α.symm a i)) := by
    rw [← hd]
    change α ((p (σ i)).1 (α.symm a)) = _
    rw [hσ]
    rfl
  rw [hu, ← mixed_single_left X R i (α.symm a i) (β.symm b), LinearEquiv.coe_toLinearMap,
    hγ, β.apply_symm_apply]

end ATG.Cancellation.Moving
