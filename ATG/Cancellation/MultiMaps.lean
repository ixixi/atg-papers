module

public import ATG.Cancellation.DegStrict
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-! Three linear actions for tensors with repeated columns and arbitrary radicals. -/

@[expose] public section
noncomputable section
namespace ATG.Cancellation.Multi

open Module LinearMap
open scoped TensorProduct

variable {I V A B C : Type}
  [AddCommGroup V] [Module ℂ V] [AddCommGroup A] [Module ℂ A]
  [AddCommGroup B] [Module ℂ B] [AddCommGroup C] [Module ℂ C]
  (X : I → V) (R : A →ₗ[ℂ] B →ₗ[ℂ] C)

def L : End ℂ A →ₗ[ℂ] A →ₗ[ℂ] B →ₗ[ℂ] C where
  toFun p := R.comp p
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

def M : End ℂ B →ₗ[ℂ] A →ₗ[ℂ] B →ₗ[ℂ] C where
  toFun q := R.compl₂ q
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

def N : End ℂ C →ₗ[ℂ] A →ₗ[ℂ] B →ₗ[ℂ] C where
  toFun s := R.compr₂ s
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

def delta : ℕ := finrank ℂ A * finrank ℂ (ker R) + finrank ℂ B * finrank ℂ (ker R.flip)

def h : ℕ := finrank ℂ (range (L R) ⊓ range (M R) : Submodule ℂ _)

def common : Submodule ℂ (A →ₗ[ℂ] B →ₗ[ℂ] C) := range (L R) ⊓ range (M R) ⊓ range (N R)

def z : ℕ := finrank ℂ (common R)

theorem effects_eq : effects R = (range (L R) ⊔ range (M R)) ⊓ range (N R) := by
  ext F
  rw [mem_effects_iff, Submodule.mem_inf, Submodule.mem_sup]
  constructor
  · rintro ⟨p,q,s,h1,h2⟩
    exact ⟨⟨_,⟨p,rfl⟩,_,⟨q,rfl⟩,LinearMap.ext fun a => LinearMap.ext fun b => (h1 a b).symm⟩,
      ⟨s,LinearMap.ext fun a => LinearMap.ext fun b => (h2 a b).symm⟩⟩
  · rintro ⟨⟨_,⟨p,rfl⟩,_,⟨q,rfl⟩,rfl⟩,s,hs⟩
    exact ⟨p,q,s,fun _ _ => rfl, fun a b => LinearMap.congr_fun (LinearMap.congr_fun hs.symm a) b⟩

theorem left_ker_iff (p : End ℂ A) : p ∈ ker (L R) ↔ ∀ a, p a ∈ ker R := by
  simp only [mem_ker]
  exact ⟨fun hp a => LinearMap.congr_fun hp a,fun hp => LinearMap.ext hp⟩

theorem right_ker_iff (q : End ℂ B) : q ∈ ker (M R) ↔ ∀ b, q b ∈ ker R.flip := by
  simp only [mem_ker]
  exact ⟨fun hq b => LinearMap.ext fun a => LinearMap.congr_fun (LinearMap.congr_fun hq a) b,
    fun hq => LinearMap.ext fun a => LinearMap.ext fun b => LinearMap.congr_fun (hq b) a⟩

theorem output_ker_iff (s : End ℂ C) :
    s ∈ ker (N R) ↔ thirdSupport R LinearMap.id ≤ ker s := by
  rw [thirdSupport_eq,Submodule.span_le]
  constructor
  · rintro hs _ ⟨⟨a,b⟩,rfl⟩
    exact LinearMap.congr_fun (LinearMap.congr_fun (mem_ker.mp hs) a) b
  · intro hs
    exact mem_ker.mpr (LinearMap.ext fun a => LinearMap.ext fun b =>
      mem_ker.mp (hs ⟨(a,b),rfl⟩))

theorem input_dimension [FiniteDimensional ℂ V] (K : Submodule ℂ (End ℂ V))
    (U : Submodule ℂ V) (hk : ∀ p, p ∈ K ↔ ∀ a, p a ∈ U) :
    finrank ℂ K = finrank ℂ V * finrank ℂ U := by
  let e : K ≃ₗ[ℂ] (V →ₗ[ℂ] U) :=
    { toFun p := p.val.codRestrict U ((hk _).mp p.property)
      invFun f := ⟨U.subtype.comp f, (hk _).mpr (fun x => (f x).property)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [e.finrank_eq,Module.finrank_linearMap]

theorem input_freedom [FiniteDimensional ℂ A] [FiniteDimensional ℂ B] :
    finrank ℂ (ker (L R)) + finrank ℂ (ker (M R)) = delta R := by
  rw [input_dimension _ _ (left_ker_iff R),input_dimension _ _ (right_ker_iff R)]
  rfl

theorem output_freedom [FiniteDimensional ℂ C] :
    finrank ℂ (ker (N R)) = finrank ℂ C *
      (finrank ℂ C - finrank ℂ (thirdSupport R LinearMap.id)) := by
  let U := thirdSupport R LinearMap.id
  let r : End ℂ C →ₗ[ℂ] U →ₗ[ℂ] C :=
    { toFun f := f.comp U.subtype
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hs : Function.Surjective r := fun f => f.exists_extend
  have he : ker (N R) = ker r := by
    ext s
    rw [output_ker_iff,mem_ker]
    exact ⟨fun h => LinearMap.ext fun a => mem_ker.mp (h a.property),
      fun h x hx => mem_ker.mpr (LinearMap.congr_fun h ⟨x,hx⟩)⟩
  have hd := r.finrank_range_add_finrank_ker
  rw [range_eq_top.mpr hs,finrank_top,Module.finrank_linearMap,Module.finrank_linearMap] at hd
  rw [he,Nat.mul_sub,Nat.mul_comm (finrank ℂ C) (finrank ℂ (thirdSupport R LinearMap.id))]
  exact Nat.eq_sub_of_add_eq' hd

end ATG.Cancellation.Multi
