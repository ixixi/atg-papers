module

public import ATG.Cancellation.GhzLabel
public import ATG.Cancellation.DegAction

/-! Choose an invertible approximating sequence and lift orthogonal label projections. -/

@[expose] public section
noncomputable section
namespace ATG.Cancellation.Moving

open Module Filter
open scoped Topology TensorProduct

variable {A B C : Type}
  [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A]
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup C] [NormedSpace ℂ C] [FiniteDimensional ℂ C]

theorem sequence {R S : A →ₗ[ℂ] B →ₗ[ℂ] C} (h : Degenerates R S) :
    ∃ T : ℕ → A →ₗ[ℂ] B →ₗ[ℂ] C, Converges T S ∧ ∀ n, LocalEquiv R (T n) := by
  let Bn := Module.finBasis ℂ (A →ₗ[ℂ] B →ₗ[ℂ] C)
  let e := Bn.equivFun
  let t : (A →ₗ[ℂ] B →ₗ[ℂ] C) ≃ₗ[ℂ] (A →L[ℂ] B →L[ℂ] C) :=
    ((LinearEquiv.refl ℂ A).arrowCongr LinearMap.toContinuousLinearMap).trans
      LinearMap.toContinuousLinearMap
  let F := LocalAction.action e
  have hc : e S ∈ closure (F.orbit (e R)) := by
    apply F.closure_le
    refine closure_mono ?_ (h.mem_closure e)
    rintro _ ⟨g,rfl⟩
    refine ⟨LocalAction.unbundle.symm g,?_⟩
    change LocalAction.transform e (LocalAction.unbundle.symm g) (e R) = e (imageBy R g)
    rw [LocalAction.transform_eq, LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply]
  obtain ⟨x,hx,ht⟩ := mem_closure_iff_seq_limit.mp hc
  refine ⟨fun n => e.symm (x n),?_,fun n => ?_⟩
  · intro φ hφ a u b v ha hb
    have hcont : Continuous (fun p : ((A →L[ℂ] B →L[ℂ] C) × A) × B => p.1.1 p.1.2 p.2) :=
      ((continuous_fst.comp continuous_fst).clm_apply (continuous_snd.comp continuous_fst)).clm_apply
        continuous_snd
    have he := ((t.toLinearMap.comp e.symm.toLinearMap).continuous_of_finiteDimensional.tendsto
      (e S)).comp (ht.comp hφ.tendsto_atTop)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply] at he
    exact (hcont.tendsto _).comp ((he.prodMk_nhds ha).prodMk_nhds hb)
  · obtain ⟨g,hg,he⟩ := hx n
    apply LocalAction.local_of_unit hg
    apply e.injective
    change LocalAction.transform e g (e R) = x n at he
    rw [LinearEquiv.apply_symm_apply]
    rwa [LocalAction.transform_eq, LinearEquiv.symm_apply_apply] at he

variable {D : Type} [AddCommGroup D] [Module ℂ D] [FiniteDimensional ℂ D]

theorem weak_sequence {R S : A →ₗ[ℂ] B →ₗ[ℂ] D} (h : Degenerates R S) :
    ∃ T : ℕ → A →ₗ[ℂ] B →ₗ[ℂ] D, (∀ n, LocalEquiv R (T n)) ∧
      ((∀ n, finrank ℂ (adj (T n)) = finrank ℂ (adj S)) →
        Upper (fun n => center (T n)) (center S)) ∧
      ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ (a : ℕ → A) (x : A) (b : B) (l : Dual ℂ D),
        Tendsto a atTop (𝓝 x) → Tendsto (fun n => l (T (φ n) (a n) b)) atTop (𝓝 (l (S x b))) := by
  let d := (Module.finBasis ℂ D).equivFun
  let : NormedAddCommGroup D := NormedAddCommGroup.induced D _ d d.injective
  let : NormedSpace ℂ D := NormedSpace.induced ℂ D _ d
  obtain ⟨T,ht,he⟩ := sequence h
  refine ⟨T,he,ht.center_upper,fun φ hφ a x b l ha => ?_⟩
  exact (l.continuous_of_finiteDimensional.tendsto _).comp (ht φ hφ a x _ b ha tendsto_const_nhds)

end ATG.Cancellation.Moving
