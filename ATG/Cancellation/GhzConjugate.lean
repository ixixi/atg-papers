module

public import ATG.Cancellation.GhzCenter
public import ATG.Cancellation.BlockSupports
public import ATG.Cancellation.DegConcise

/-! Conjugacy along an orbit and equality of the two endpoint adjoint spaces. -/

@[expose] public section
noncomputable section
namespace ATG.Cancellation.Moving

open Module
open scoped TensorProduct

variable {A B C : Type}
  [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A]
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [AddCommGroup C] [Module ℂ C]

def conjugate (p : A ≃ₗ[ℂ] A) (q : B ≃ₗ[ℂ] B) : Pair A B ≃ₗ[ℂ] Pair A B :=
  LinearEquiv.prodCongr
    (LinearMap.toContinuousLinearMap.symm.trans (p.conj.trans LinearMap.toContinuousLinearMap))
    (LinearMap.toContinuousLinearMap.symm.trans (q.conj.trans LinearMap.toContinuousLinearMap))

variable {R S : A →ₗ[ℂ] B →ₗ[ℂ] C} {p : A ≃ₗ[ℂ] A} {q : B ≃ₗ[ℂ] B} {f : C ≃ₗ[ℂ] C}

theorem conjugate_mul (u v : Pair A B) : conjugate p q (u*v) = conjugate p q u * conjugate p q v := by
  apply Prod.ext
  · apply ContinuousLinearMap.ext
    intro a
    change p (u.1 (v.1 (p.symm a))) = p (u.1 (p.symm (p (v.1 (p.symm a)))))
    rw [LinearEquiv.symm_apply_apply]
  · apply ContinuousLinearMap.ext
    intro b
    change q (u.2 (v.2 (q.symm b))) = q (u.2 (q.symm (q (v.2 (q.symm b)))))
    rw [LinearEquiv.symm_apply_apply]

theorem conjugate_adj (h : ∀ a b, f (R a b) = S (p a) (q b)) (u : Pair A B) :
    conjugate p q u ∈ adj S ↔ u ∈ adj R := by
  refine ⟨fun hu a b => ?_,fun hu => adjoint_transport h hu⟩
  apply f.injective
  have he := hu (p a) (q b)
  change S (p (u.1 (p.symm (p a)))) (q b) = S (p a) (q (u.2 (q.symm (q b)))) at he
  rw [LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply] at he
  rw [h,h]
  exact he

theorem conjugate_center (h : ∀ a b, f (R a b) = S (p a) (q b)) (u : Pair A B) :
    conjugate p q u ∈ center S ↔ u ∈ center R := by
  constructor
  · intro hu
    refine ⟨(conjugate_adj h _).mp hu.1,fun v hv => ?_⟩
    apply (conjugate p q).injective
    rw [conjugate_mul,conjugate_mul]
    exact hu.2 _ ((conjugate_adj h _).mpr hv)
  · intro hu
    refine ⟨(conjugate_adj h _).mpr hu.1,fun v hv => ?_⟩
    obtain ⟨w,rfl⟩ := (conjugate p q).surjective v
    unfold Commute SemiconjBy
    rw [← conjugate_mul,← conjugate_mul,(hu.2 _ ((conjugate_adj h _).mp hv)).eq]

theorem dim_conjugate (h : LocalEquiv R S) :
    finrank ℂ (adj S) = finrank ℂ (adj R) ∧ finrank ℂ (center S) = finrank ℂ (center R) := by
  obtain ⟨p,q,f,he⟩ := h
  have aux (U W : Submodule ℂ (Pair A B))
      (hu : ∀ u, conjugate p q u ∈ W ↔ u ∈ U) : finrank ℂ W = finrank ℂ U := by
    have hw : W = U.map (conjugate p q).toLinearMap := by
      ext v
      obtain ⟨u,rfl⟩ := (conjugate p q).surjective v
      rw [hu]
      exact ⟨fun h => ⟨_,h,rfl⟩,fun ⟨_,h,e⟩ => (conjugate p q).injective e ▸ h⟩
    rw [hw, LinearEquiv.finrank_map_eq]
  exact ⟨aux _ _ (conjugate_adj he),aux _ _ (conjugate_center he)⟩

variable {I V : Type} [Fintype I] [AddCommGroup V] [Module ℂ V] {X Y : I → V}

omit [FiniteDimensional ℂ A] [FiniteDimensional ℂ B] in
theorem adj_mixed_le (hx : Simple X) (Y : I → V) :
    adj (mixed X R) ≤ adj (mixed Y R) := by
  classical
  intro u hu a b
  rw [mixed_apply,mixed_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [adjoint_block_left hx hu, adjoint_block_right hx hu, adjoint_diag hx hu i]

omit [FiniteDimensional ℂ A] [FiniteDimensional ℂ B] in
theorem endpoints (hx : Simple X) (hy : Simple Y) (R : A →ₗ[ℂ] B →ₗ[ℂ] C) :
    adj (mixed X R) = adj (mixed Y R) ∧ center (mixed X R) = center (mixed Y R) := by
  have ha := le_antisymm (adj_mixed_le (R := R) hx Y) (adj_mixed_le hy X)
  refine ⟨ha,?_⟩
  ext p
  change (_ ∈ adj _ ∧ ∀ q ∈ adj (mixed X R), Commute p q) ↔
    (_ ∈ adj _ ∧ ∀ q ∈ adj (mixed Y R), Commute p q)
  rw [ha]

end ATG.Cancellation.Moving
