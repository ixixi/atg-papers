module

public import ATG.Cancellation.GhzCopies
public import ATG.Cancellation.GhzDet

/-! Adding an arbitrary nondegenerate bilinear pairing on the two input legs. -/

@[expose] public section
noncomputable section
namespace ATG.Cancellation

open Module
open scoped TensorProduct

theorem ghz_ne_zero {q : ℕ} (hq : 0 < q) : ghz q ≠ 0 := by
  intro he
  have h := congrFun (LinearMap.congr_fun (LinearMap.congr_fun he 1) 1) ⟨0,hq⟩
  simp [ghz] at h

variable {I V : Type} [Fintype I] [AddCommGroup V] [Module ℂ V]

theorem mixed_ghz_one_iff (X Y : I → V) :
    Degenerates (mixed X (ghz 1)) (mixed Y (ghz 1)) ↔ Degenerates (labelled X) (labelled Y) := by
  let f := (TensorProduct.piScalarRight ℂ ℂ V (Fin 1)).trans (LinearEquiv.funUnique (Fin 1) ℂ V)
  let p := LinearEquiv.piCongrRight (fun _ : I => LinearEquiv.funUnique (Fin 1) ℂ ℂ)
  have ht (Z : I → V) (a b : I → Fin 1 → ℂ) :
      f (mixed Z (ghz 1) a b) = labelled Z (p a) (p b) := by
    change (TensorProduct.piScalarRight ℂ ℂ V (Fin 1) (mixed Z (ghz 1) a b)) default =
      ∑ i, (a i default * b i default) • Z i
    simp [ghz, Finset.sum_apply]
  have hu (Z : I → V) (a b : I → ℂ) :
      f.symm (labelled Z a b) = mixed Z (ghz 1) (p.symm a) (p.symm b) := by
    apply f.symm_apply_eq.mpr
    rw [ht,p.apply_symm_apply,p.apply_symm_apply]
  exact ⟨fun h => h.transport p p f (ht X) (ht Y),
    fun h => h.transport p.symm p.symm f.symm (hu X) (hu Y)⟩

/-- Repeat each column r times within the same output space. -/
def repeated (r : ℕ) (X : I → V) (i : I × Fin r) := X i.1

theorem repeated_iff [FiniteDimensional ℂ V] {r : ℕ} (hr : 0 < r) {X Y : I → V}
    (hy : ∀ i, Y i ≠ 0) :
    Degenerates (labelled (repeated r X)) (labelled (repeated r Y)) ↔
      Degenerates (labelled X) (labelled Y) := by
  classical
  rw [labelled_degenerates_iff hy]
  constructor
  · intro h
    obtain ⟨f,a,hf⟩ := Slices.det_limit h
    apply Slices.scaled_of_products hr hy f a
    intro l
    simpa [Fintype.prod_prod_type,repeated,Finset.prod_pow] using hf l
  · rintro ⟨σ,f,c,hc⟩
    exact degenerates_of_scaled (Equiv.prodCongr σ (Equiv.refl _)) f
      (fun n i => c n i.1) (fun i => hc i.1)

/-- The grouped product of a diagonal tensor with a bilinear pairing of rank r. -/
def ghzDot (q r : ℕ) :
    (Fin q × Fin r → ℂ) →ₗ[ℂ] (Fin q × Fin r → ℂ) →ₗ[ℂ] Fin q → ℂ :=
  LinearMap.mk₂ ℂ (fun a b h => ∑ k, a (h,k) * b (h,k))
    (by intros; ext; simp [add_mul,Finset.sum_add_distrib])
    (by intros; ext; simp [mul_assoc,Finset.mul_sum])
    (by intros; ext; simp [mul_add,Finset.sum_add_distrib])
    (by intros; ext; simp [mul_left_comm,Finset.mul_sum])

theorem ghzDot_ne_zero {q r : ℕ} (hq : 0 < q) (hr : 0 < r) : ghzDot q r ≠ 0 := by
  intro he
  have h := congrFun (LinearMap.congr_fun (LinearMap.congr_fun he 1) 1) ⟨0,hq⟩
  simp [ghzDot, hr.ne'] at h

def reorderDot (q r : ℕ) (I : Type) :
    (I → Fin q × Fin r → ℂ) ≃ₗ[ℂ] ((Fin q × I) × Fin r → ℂ) where
  toFun a b := a b.1.2 (b.1.1,b.2)
  invFun b i h := b ((h.1,i),h.2)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem mixed_ghzDot (q r : ℕ) (X : I → V) (a b : I → Fin q × Fin r → ℂ) :
    TensorProduct.piScalarRight ℂ ℂ V (Fin q) (mixed X (ghzDot q r) a b) =
      labelled (repeated r (copies q X)) (reorderDot q r I a) (reorderDot q r I b) := by
  funext h
  simp [mixed_apply,labelled,labelledOver,repeated,copies,ghzDot,Fintype.sum_prod_type,Finset.sum_apply,
    Pi.single_apply,reorderDot,smul_ite,Finset.sum_smul]

theorem mixed_ghzDot_iff [FiniteDimensional ℂ V] (q : ℕ) {r : ℕ} (hr : 0 < r)
    {X Y : I → V} (hy : ∀ i, Y i ≠ 0) :
    Degenerates (mixed X (ghzDot q r)) (mixed Y (ghzDot q r)) ↔
      Degenerates (mixed X (ghz q)) (mixed Y (ghz q)) := by
  let f := TensorProduct.piScalarRight ℂ ℂ V (Fin q)
  let p := reorderDot q r I
  have he (Z : I → V) (a b : (Fin q × I) × Fin r → ℂ) :
      f.symm (labelled (repeated r (copies q Z)) a b) = mixed Z (ghzDot q r) (p.symm a) (p.symm b) := by
    apply f.symm_apply_eq.mpr
    rw [mixed_ghzDot, show reorderDot q r I = p from rfl, p.apply_symm_apply, p.apply_symm_apply]
  have hn (i : Fin q × I) : copies q Y i ≠ 0 := by
    intro h
    exact hy i.2 (by simpa [copies] using congrFun h i.1)
  rw [mixed_ghz_iff,← repeated_iff hr hn]
  exact ⟨fun h => h.transport p p f (mixed_ghzDot q r X) (mixed_ghzDot q r Y),
    fun h => h.transport p.symm p.symm f.symm (he X) (he Y)⟩

end ATG.Cancellation
