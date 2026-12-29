module

public import ATG.Cancellation.DegLimit
public import Mathlib.LinearAlgebra.TensorProduct.Pi

/-! Direct sums of records and the grouped product with a diagonal tensor. -/

@[expose] public section
noncomputable section
namespace ATG.Cancellation

open Module
open scoped TensorProduct

variable {A B C D E F : Type}
  [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B] [AddCommGroup C] [Module ℂ C]
  [AddCommGroup D] [Module ℂ D] [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]

theorem Degenerates.transport {R S : A →ₗ[ℂ] B →ₗ[ℂ] C} {U W : D →ₗ[ℂ] E →ₗ[ℂ] F}
    (h : Degenerates R S) (p : A ≃ₗ[ℂ] D) (q : B ≃ₗ[ℂ] E) (f : C ≃ₗ[ℂ] F)
    (hR : ∀ a b, f (R a b) = U (p a) (q b))
    (hS : ∀ a b, f (S a b) = W (p a) (q b)) : Degenerates U W := by
  obtain ⟨g,hg⟩ := h
  let L : (A →ₗ[ℂ] B →ₗ[ℂ] C) →ₗ[ℂ] (D →ₗ[ℂ] E →ₗ[ℂ] F) :=
    { toFun := fun Z => ((Z.comp p.symm.toLinearMap).compl₂ q.symm.toLinearMap).compr₂ f.toLinearMap
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp }
  let k : ℕ → Changes D E F := fun n =>
    (p.toLinearMap.comp ((g n).1.comp p.symm.toLinearMap),
     q.toLinearMap.comp ((g n).2.1.comp q.symm.toLinearMap),
     f.toLinearMap.comp ((g n).2.2.comp f.symm.toLinearMap))
  have he (n : ℕ) : L (imageBy R (g n)) = imageBy U (k n) := by
    ext a b
    simp [L,k,← hR]
  have hs : L S = W := by ext a b; simp [L,hS]
  refine ⟨k,fun l => ?_⟩
  simpa only [LinearMap.comp_apply,he,hs] using hg (l.comp L)

variable {I V : Type} [AddCommGroup V] [Module ℂ V]

/-- The diagonal tensor on three spaces of dimension q. -/
def ghz (q : ℕ) : (Fin q → ℂ) →ₗ[ℂ] (Fin q → ℂ) →ₗ[ℂ] Fin q → ℂ :=
  LinearMap.mk₂ ℂ (fun a b i => a i * b i)
    (by intros; ext; simp [add_mul]) (by intros; ext; simp [mul_assoc])
    (by intros; ext; simp [mul_add]) (by intros; ext; simp [mul_left_comm])

/-- Place each copy of the full list in its own summand. -/
def copies (q : ℕ) (X : I → V) (a : Fin q × I) : Fin q → V := Pi.single a.1 (X a.2)

theorem Simple.copies {X : I → V} (hx : Simple X) (q : ℕ) : Simple (copies q X) := by
  constructor
  · rintro ⟨h,i⟩ he
    exact hx.1 i (by simpa [ATG.Cancellation.copies] using congrFun he h)
  · rintro ⟨g,i⟩ ⟨h,j⟩ hij c he
    by_cases e : g = h
    · subst h
      exact hx.2 i j (fun e => hij (by rw [e])) c (by simpa [ATG.Cancellation.copies] using congrFun he g)
    · exact hx.1 i (by simpa [ATG.Cancellation.copies,Pi.single_eq_of_ne e] using congrFun he g)

def reorder (q : ℕ) (I : Type) : (I → Fin q → ℂ) ≃ₗ[ℂ] (Fin q × I → ℂ) where
  toFun a b := a b.2 b.1
  invFun b i h := b (h,i)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [Fintype I]

theorem mixed_ghz (q : ℕ) (X : I → V) (a b : I → Fin q → ℂ) :
    TensorProduct.piScalarRight ℂ ℂ V (Fin q) (mixed X (ghz q) a b) =
      labelled (copies q X) (reorder q I a) (reorder q I b) := by
  funext h
  simp [mixed_apply, labelled,labelledOver, copies, ghz, Fintype.sum_prod_type, Finset.sum_apply,
    Pi.single_apply, reorder, smul_ite]

theorem mixed_ghz_iff (q : ℕ) (X Y : I → V) :
    Degenerates (mixed X (ghz q)) (mixed Y (ghz q)) ↔
      Degenerates (labelled (copies q X)) (labelled (copies q Y)) := by
  let f := TensorProduct.piScalarRight ℂ ℂ V (Fin q)
  let p := reorder q I
  have he (Z : I → V) (a b : Fin q × I → ℂ) :
      f.symm (labelled (copies q Z) a b) = mixed Z (ghz q) (p.symm a) (p.symm b) := by
    apply f.symm_apply_eq.mpr
    rw [mixed_ghz, show reorder q I = p from rfl, p.apply_symm_apply, p.apply_symm_apply]
  exact ⟨fun h => h.transport p p f (mixed_ghz q X) (mixed_ghz q Y),
    fun h => h.transport p.symm p.symm f.symm (he X) (he Y)⟩

end ATG.Cancellation
