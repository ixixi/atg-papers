module

public import ATG.Cancellation.MultiMaps

/-! Input equations for an ordered pair of labels, including the diagonal. -/

@[expose] public section
noncomputable section
namespace ATG.Cancellation.Multi

open Module LinearMap
open scoped TensorProduct Classical

variable {I V A B C : Type}
  [AddCommGroup V] [Module ℂ V] [AddCommGroup A] [Module ℂ A]
  [AddCommGroup B] [Module ℂ B] [AddCommGroup C] [Module ℂ C]
  (R : A →ₗ[ℂ] B →ₗ[ℂ] C) {x y : V}

def block (x y : V) : Submodule ℂ (End ℂ A × End ℂ B) where
  carrier := {u | ∀ a b, x ⊗ₜ[ℂ] R (u.1 a) b = y ⊗ₜ[ℂ] R a (u.2 b)}
  zero_mem' := by intro a b; simp
  add_mem' := by
    intro u v hu hv a b
    simp [TensorProduct.tmul_add,hu a b,hv a b]
  smul_mem' := by
    intro t u hu a b
    simp [TensorProduct.tmul_smul,hu a b]

def value (x y : V) : block R x y →ₗ[ℂ] A →ₗ[ℂ] B →ₗ[ℂ] C :=
  (L R).comp ((LinearMap.fst ℂ _ _).comp (block R x y).subtype)

theorem value_null (hy : y ≠ 0) (u : block R x y) (hu : u ∈ ker (value R x y)) :
    u.val.2 ∈ ker (M R) := by
  have h0 : L R u.val.1 = 0 := mem_ker.mp hu
  apply mem_ker.mpr
  ext a b
  apply column_injective (𝕜 := ℂ) hy
  change y ⊗ₜ[ℂ] R a (u.val.2 b) = y ⊗ₜ[ℂ] (0 : C)
  rw [← u.property a b,show R (u.val.1 a) b = 0 from
    LinearMap.congr_fun (LinearMap.congr_fun h0 a) b]
  simp

def valueKerEquiv (x : V) (hy : y ≠ 0) :
    ker (value R x y) ≃ₗ[ℂ] (ker (L R) × ker (M R)) where
  toFun u := (⟨u.val.val.1,u.property⟩,⟨u.val.val.2,value_null R hy _ u.property⟩)
  invFun v := ⟨⟨(v.1.val,v.2.val),by
    intro a b
    have hl : R (v.1.val a) b = 0 :=
      LinearMap.congr_fun (LinearMap.congr_fun (mem_ker.mp v.1.property) a) b
    have hr : R a (v.2.val b) = 0 :=
      LinearMap.congr_fun (LinearMap.congr_fun (mem_ker.mp v.2.property) a) b
    simp [hl,hr]⟩,v.1.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

theorem value_range (hx : x ≠ 0) (hy : y ≠ 0) (c : ℂ) (he : x = c • y) :
    range (value R x y) = range (L R) ⊓ range (M R) := by
  have hc : c ≠ 0 := fun h => hx (by simp [he,h])
  subst x
  apply le_antisymm
  · rintro _ ⟨u,rfl⟩
    refine ⟨⟨u.val.1,rfl⟩,?_⟩
    apply (Submodule.smul_mem_iff _ hc).mp
    refine ⟨u.val.2,?_⟩
    ext a b
    apply column_injective (𝕜 := ℂ) hy
    change y ⊗ₜ[ℂ] R a (u.val.2 b) = y ⊗ₜ[ℂ] (c • R (u.val.1 a) b)
    simpa only [TensorProduct.tmul_smul,TensorProduct.smul_tmul] using (u.property a b).symm
  · rintro _ ⟨⟨p,rfl⟩,q,hq⟩
    refine ⟨⟨(p,c • q),?_⟩,rfl⟩
    intro a b
    have he : R a (q b) = R (p a) b := LinearMap.congr_fun (LinearMap.congr_fun hq a) b
    simp [he,TensorProduct.tmul_smul,TensorProduct.smul_tmul]

theorem value_zero (hy : y ≠ 0) (hne : ¬ ∃ c : ℂ, x = c • y) :
    range (value R x y) = ⊥ := by
  apply eq_bot_iff.mpr
  rintro _ ⟨u,rfl⟩
  rw [Submodule.mem_bot]
  ext a b
  exact (Stab.independent_terms (fun c he => hne ⟨c,he⟩) hy
    (show x ⊗ₜ[ℂ] R (u.val.1 a) b + y ⊗ₜ[ℂ] (-R a (u.val.2 b)) = 0 by
      rw [u.property a b,TensorProduct.tmul_neg,add_neg_cancel])).1

variable [FiniteDimensional ℂ A] [FiniteDimensional ℂ B]

theorem block_dimension (hx : x ≠ 0) (hy : y ≠ 0) :
    finrank ℂ (block R x y) = delta R + if ∃ c : ℂ, x = c • y then h R else 0 := by
  rw [← (value R x y).finrank_range_add_finrank_ker,(valueKerEquiv R x hy).finrank_eq,
    Module.finrank_prod,input_freedom, Nat.add_comm]
  by_cases hp : ∃ c : ℂ, x = c • y
  · rw [ite_eq_left hp,value_range R hx hy _ hp.choose_spec]
    rfl
  · rw [ite_eq_right hp,value_zero R hy hp,finrank_bot]

end ATG.Cancellation.Multi
