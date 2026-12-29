module

public import ATG.Cancellation.Central

/-! Minimum-dimensional nonzero central supports form a finite nonempty family. -/

@[expose] public section
noncomputable section
namespace ATG.Cancellation

open Module

variable {A B C : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
  [AddCommGroup C] [Module ℂ C] {R : A →ₗ[ℂ] B →ₗ[ℂ] C}

/-- Equal-dimensional supports are recorded without multiplicities. -/
def MinSupport (R : A →ₗ[ℂ] B →ₗ[ℂ] C) (U : Submodule ℂ C) : Prop :=
  U ≠ ⊥ ∧ (∃ p, CentralProj R p ∧ thirdSupport R p = U) ∧
    ∀ p, CentralProj R p → thirdSupport R p ≠ ⊥ →
      finrank ℂ U ≤ finrank ℂ (thirdSupport R p)

theorem exists_minSupport (hR : R ≠ 0) :
    ∃ U, MinSupport R U := by
  classical
  let P := fun n : ℕ => ∃ p, CentralProj R p ∧ thirdSupport R p ≠ ⊥ ∧
    finrank ℂ (thirdSupport R p) = n
  have hex : ∃ n, P n := by
    refine ⟨_, LinearMap.id, central_id _, third_ne_bot.mpr ?_, rfl⟩
    by_contra! hz
    exact hR (LinearMap.ext fun a => LinearMap.ext fun b => hz a b)
  obtain ⟨p, hp, hn, hr⟩ := Nat.find_spec hex
  refine ⟨_, hn, ⟨p, hp, rfl⟩, fun q hq hqn => ?_⟩
  rw [hr]
  exact Nat.find_min' hex ⟨q, hq, hqn, rfl⟩

variable [FiniteDimensional ℂ C]

/-- Representatives for two different minimum supports multiply to zero after testing by R. -/
theorem minSupport_orthogonal {U W : Submodule ℂ C} (hU : MinSupport R U)
    (hW : MinSupport R W) (hd : U ≠ W)
    {p u : Module.End ℂ A} (hp : CentralProj R p) (hu : CentralProj R u)
    (hep : thirdSupport R p = U) (heu : thirdSupport R u = W) (a : A) (b : B) :
    R (p (u a)) b = 0 := by
  by_contra hn
  have hne : thirdSupport R (p.comp u) ≠ ⊥ := third_ne_bot.mpr ⟨a, b, hn⟩
  have hc := central_comp hp hu
  have hl := third_comp_le (u := u) hp
  rw [hep, heu] at hl
  have eU := Submodule.eq_of_le_of_finrank_le (hl.trans inf_le_left) (hU.2.2 _ hc hne)
  have eW := Submodule.eq_of_le_of_finrank_le (hl.trans inf_le_right) (hW.2.2 _ hc hne)
  exact hd (eU.symm.trans eW)

theorem minSupport_finite [FiniteDimensional ℂ A] (R : A →ₗ[ℂ] B →ₗ[ℂ] C) :
    Set.Finite {U | MinSupport R U} := by
  classical
  let J := {U : Submodule ℂ C // MinSupport R U}
  choose p hp he using fun j : J => j.property.2.1
  have hli : LinearIndependent ℂ p := by
    refine linearIndependent_iff'.mpr fun s f h k hk => ?_
    have hk' : thirdSupport R (p k) ≠ ⊥ := (he k).symm ▸ k.property.1
    obtain ⟨a, b, hn⟩ := third_ne_bot.mp hk'
    have hv := congrArg (fun F : Module.End ℂ A => R (F (p k a)) b) h
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.zero_apply, map_sum,
      map_zero, map_smul] at hv
    rw [Finset.sum_eq_single_of_mem k hk] at hv
    · rw [(hp k).2.1] at hv
      exact (smul_eq_zero.mp hv).resolve_right hn
    · intro j _ hj
      have hne : j.val ≠ k.val := fun h' => hj (Subtype.ext h')
      rw [minSupport_orthogonal j.property k.property hne (hp j) (hp k) (he j) (he k),
        smul_zero]
  exact Set.finite_coe_iff.mp hli.finite

end ATG.Cancellation
