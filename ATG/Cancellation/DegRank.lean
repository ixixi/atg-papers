module

public import ATG.Cancellation.DegAction
public import ATG.Cancellation.GhzRank

/-! Differential rank is constant under equivalence and cannot increase in a limit. -/

@[expose] public section
noncomputable section
namespace ATG.Cancellation

open Filter Module LocalAction
open scoped Topology

theorem LocalAction.sequence_normed {A B C : Type}
    [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup C] [NormedSpace ℂ C] [FiniteDimensional ℂ C]
    {R S : A →ₗ[ℂ] B →ₗ[ℂ] C} (h : Degenerates R S) :
    ∃ U : ℕ → A →ₗ[ℂ] B →ₗ[ℂ] C, (∀ n, LocalEquiv R (U n)) ∧
      ∀ l : Dual ℂ (A →ₗ[ℂ] B →ₗ[ℂ] C), Tendsto (fun n => l (U n)) atTop (𝓝 (l S)) := by
  let e := (Module.finBasis ℂ (A →ₗ[ℂ] B →ₗ[ℂ] C)).equivFun
  have hc : e S ∈ closure ((action e).orbit (e R)) := by
    apply (action e).closure_le
    refine closure_mono ?_ (h.mem_closure e)
    rintro _ ⟨g,rfl⟩
    refine ⟨unbundle.symm g,?_⟩
    change transform e (unbundle.symm g) (e R) = e (imageBy R g)
    rw [transform_eq, LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply]
  obtain ⟨x,hx,ht⟩ := mem_closure_iff_seq_limit.mp hc
  refine ⟨fun n => e.symm (x n), ?_, ?_⟩
  · intro n
    obtain ⟨g,hg,he⟩ := hx n
    apply local_of_unit hg
    apply e.injective
    change transform e g (e R) = x n at he
    rwa [transform_eq, LinearEquiv.symm_apply_apply, ← e.apply_symm_apply (x n)] at he
  · intro l
    have hcont : Continuous (fun z => l (e.symm z)) :=
      (l.comp e.symm.toLinearMap).continuous_of_finiteDimensional
    simpa only [Function.comp_def, LinearEquiv.symm_apply_apply] using
      (hcont.tendsto (e S)).comp ht

variable {A B C : Type}
  [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
  [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
  [AddCommGroup C] [Module ℂ C] [FiniteDimensional ℂ C]
  {R S : A →ₗ[ℂ] B →ₗ[ℂ] C}

/-- Invertible approximations to an arbitrary one-term degeneration. -/
theorem Degenerates.equiv_sequence (h : Degenerates R S) :
    ∃ U : ℕ → A →ₗ[ℂ] B →ₗ[ℂ] C, (∀ n, LocalEquiv R (U n)) ∧
      ∀ l : Dual ℂ (A →ₗ[ℂ] B →ₗ[ℂ] C), Tendsto (fun n => l (U n)) atTop (𝓝 (l S)) := by
  let a := (Module.finBasis ℂ A).equivFun
  let b := (Module.finBasis ℂ B).equivFun
  let c := (Module.finBasis ℂ C).equivFun
  let : NormedAddCommGroup A := NormedAddCommGroup.induced A _ a a.injective
  let : NormedSpace ℂ A := NormedSpace.induced ℂ A _ a
  let : NormedAddCommGroup B := NormedAddCommGroup.induced B _ b b.injective
  let : NormedSpace ℂ B := NormedSpace.induced ℂ B _ b
  let : NormedAddCommGroup C := NormedAddCommGroup.induced C _ c c.injective
  let : NormedSpace ℂ C := NormedSpace.induced ℂ C _ c
  exact LocalAction.sequence_normed h

theorem LocalEquiv.tangent_rank_le (h : LocalEquiv R S) :
    finrank ℂ (LinearMap.range (tangent S)) ≤ finrank ℂ (LinearMap.range (tangent R)) := by
  obtain ⟨p,q,f,he⟩ := h
  let L : End ℂ (A →ₗ[ℂ] B →ₗ[ℂ] C) :=
    { toFun := fun x => ((x.comp p.symm.toLinearMap).compl₂ q.symm.toLinearMap).compr₂
        f.toLinearMap
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp }
  apply le_trans _ (Submodule.finrank_map_le L _)
  apply Submodule.finrank_mono
  rintro _ ⟨g,rfl⟩
  let t := (p.symm.conj g.1, q.symm.conj g.2.1, f.symm.conj g.2.2)
  refine ⟨tangent R t, ⟨t,rfl⟩, ?_⟩
  ext a b
  change f (tangent R t (p.symm a) (q.symm b)) = _
  rw [tangent_apply, tangent_apply, map_add, map_add, he, he]
  simp only [t, LinearEquiv.conj_apply_apply, LinearEquiv.symm_symm,
    LinearEquiv.apply_symm_apply, he]

theorem LocalEquiv.tangent_rank_eq (h : LocalEquiv R S) :
    finrank ℂ (LinearMap.range (tangent R)) = finrank ℂ (LinearMap.range (tangent S)) := by
  refine le_antisymm (LocalEquiv.tangent_rank_le ?_) h.tangent_rank_le
  obtain ⟨p,q,f,he⟩ := h
  refine ⟨p.symm, q.symm, f.symm, fun a b => ?_⟩
  apply f.injective
  simp [he]

theorem Degenerates.tangent_rank_le (h : Degenerates R S) :
    finrank ℂ (LinearMap.range (tangent S)) ≤ finrank ℂ (LinearMap.range (tangent R)) := by
  obtain ⟨U,hu,ht⟩ := h.equiv_sequence
  refine finrank_range_limit_le (fun n => tangent (U n)) (tangent S) ?_ _
    (fun n => (hu n).tangent_rank_le)
  intro x l
  let D : End ℂ (A →ₗ[ℂ] B →ₗ[ℂ] C) :=
    { toFun := fun T => tangent T x
      map_add' := by intros; ext; simp [tangent_apply]; abel
      map_smul' := by intros; ext; simp [tangent_apply, smul_add] }
  exact ht (l.comp D)

end ATG.Cancellation
