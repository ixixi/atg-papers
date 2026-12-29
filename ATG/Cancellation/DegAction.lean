module

public import ATG.Cancellation.DegLimit
public import ATG.Cancellation.DegOrbit
public import Mathlib.Algebra.Group.Units.Opposite
public import Mathlib.LinearAlgebra.Basis.MulOpposite
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-! The three-leg action on a bilinear map. -/

@[expose] public section
noncomputable section
namespace ATG.Cancellation.LocalAction

open Module Slice
open scoped TensorProduct

variable {G T : Type} [NormedRing G] [NormedAlgebra ℂ G]
    [NormedAddCommGroup T] [NormedSpace ℂ T]

theorem triple_deriv (L M N : G →L[ℂ] T →L[ℂ] T)
    (hl : ∀ z, L 1 z = z) (hm : ∀ z, M 1 z = z) (hn : ∀ z, N 1 z = z) (x : T) :
    HasStrictFDerivAt (fun p : G × T => N p.1 (M p.1 (L p.1 p.2)))
      ((L.flip x + M.flip x + N.flip x).coprod (ContinuousLinearMap.id ℂ T)) (1,x) := by
  have h (f : G →L[ℂ] T →L[ℂ] T) :=
    f.hasStrictFDerivAt.comp (1,x) hasStrictFDerivAt_fst
  convert! (h N).clm_apply ((h M).clm_apply ((h L).clm_apply hasStrictFDerivAt_snd)) using 1
  apply ContinuousLinearMap.ext
  intro z
  simp [hl, hm, hn, add_comm, add_left_comm]

variable {A B C : Type}
  [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A]
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup C] [NormedSpace ℂ C] [FiniteDimensional ℂ C]
  [FiniteDimensional ℂ T]

/-- Opposite multiplication on the two covector spaces. -/
abbrev Parameters (A B C : Type)
    [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedAddCommGroup C] [NormedSpace ℂ C] :=
  (A →L[ℂ] A)ᵐᵒᵖ × (B →L[ℂ] B)ᵐᵒᵖ × (C →L[ℂ] C)

local notation "P" => Parameters A B C


def unbundle : P ≃ₗ[ℂ] Changes A B C :=
  LinearEquiv.prodCongr
    ((MulOpposite.opLinearEquiv ℂ).symm.trans LinearMap.toContinuousLinearMap.symm)
    (LinearEquiv.prodCongr
      ((MulOpposite.opLinearEquiv ℂ).symm.trans LinearMap.toContinuousLinearMap.symm)
      LinearMap.toContinuousLinearMap.symm)

variable (e : (A →ₗ[ℂ] B →ₗ[ℂ] C) ≃ₗ[ℂ] T)

def inputA : P →ₗ[ℂ] T →ₗ[ℂ] T :=
  LinearMap.mk₂ ℂ (fun (g : P) (x : T) => e ((e.symm x).comp (unbundle g).1))
    (by intros; simp [LinearMap.comp_add]) (by intros; simp [LinearMap.comp_smul])
    (by intros; simp [LinearMap.add_comp]) (by intros; simp [LinearMap.smul_comp])

def inputB : P →ₗ[ℂ] T →ₗ[ℂ] T :=
  LinearMap.mk₂ ℂ (fun (g : P) (x : T) => e ((e.symm x).compl₂ (unbundle g).2.1))
    (by intros; rw [← map_add]; congr 1; ext; simp)
    (by intros; rw [← map_smul]; congr 1; ext; simp)
    (by intros; rw [← map_add]; congr 1; ext; simp)
    (by intros; rw [← map_smul]; congr 1; ext; simp)

def output : P →ₗ[ℂ] T →ₗ[ℂ] T :=
  LinearMap.mk₂ ℂ (fun (g : P) (x : T) => e ((e.symm x).compr₂ (unbundle g).2.2))
    (by intros; rw [← map_add]; congr 1)
    (by intros; rw [← map_smul]; congr 1)
    (by intros; rw [← map_add]; congr 1; ext; simp)
    (by intros; rw [← map_smul]; congr 1; ext; simp)

def transform (g : P) : T →L[ℂ] T :=
  ((output e g).comp ((inputB e g).comp (inputA e g))).toContinuousLinearMap

theorem transform_eq (g : P) (x : T) :
    transform e g x = e (imageBy (e.symm x) (unbundle g)) := by
  simp [transform, output, inputB, inputA, imageBy]

theorem transform_one (x : T) : transform e 1 x = x := by
  rw [transform_eq, ← e.apply_symm_apply x]
  simp only [LinearEquiv.symm_apply_apply]
  congr 1

theorem transform_mul (g h : P) (x : T) :
    transform e (g*h) x = transform e g (transform e h x) := by
  simp only [transform_eq, LinearEquiv.symm_apply_apply]
  congr 1

def derivative (x : T) : P →L[ℂ] T :=
  (e.toLinearMap.comp ((tangent (e.symm x)).comp unbundle.toLinearMap)).toContinuousLinearMap

def bundle [FiniteDimensional ℂ G] (m : G →ₗ[ℂ] T →ₗ[ℂ] T) : G →L[ℂ] T →L[ℂ] T :=
  (LinearMap.toContinuousLinearMap.toLinearMap.comp m).toContinuousLinearMap

theorem transform_cont : Continuous (fun p : P × T => transform e p.1 p.2) :=
  ((bundle (G := P) (output e)).continuous.comp continuous_fst).clm_apply
    (((bundle (G := P) (inputB e)).continuous.comp continuous_fst).clm_apply
      (((bundle (G := P) (inputA e)).continuous.comp continuous_fst).clm_apply continuous_snd))

theorem transform_deriv (x : T) :
    HasStrictFDerivAt (fun p : P × T => transform e p.1 p.2)
      ((derivative e x).coprod (ContinuousLinearMap.id ℂ T)) (1,x) := by
  have hA (z : T) : bundle (G := P) (inputA e) (1 : P) z = z := by
    change e ((e.symm z).comp LinearMap.id) = z
    simp
  have hB (z : T) : bundle (G := P) (inputB e) (1 : P) z = z := by
    change e ((e.symm z).compl₂ LinearMap.id) = z
    simp
  have hC (z : T) : bundle (G := P) (output e) (1 : P) z = z := by
    change e ((e.symm z).compr₂ LinearMap.id) = z
    simp
  have hd : derivative e x = (bundle (G := P) (inputA e)).flip x +
      (bundle (G := P) (inputB e)).flip x + (bundle (G := P) (output e)).flip x := by
    apply ContinuousLinearMap.ext
    intro g
    change e (tangent (e.symm x) (unbundle g)) =
      e ((e.symm x).comp (unbundle g).1) + e ((e.symm x).compl₂ (unbundle g).2.1) +
      e ((e.symm x).compr₂ (unbundle g).2.2)
    rw [← map_add, ← map_add]
    rfl
  rw [hd]
  exact triple_deriv _ _ _ hA hB hC x

def action : Slice.Action P T where
  act := transform e
  d := derivative e
  one := transform_one e
  mul := transform_mul e
  cont := transform_cont e
  deriv := transform_deriv e
  poly := by
    intro ι _ l x
    have h := (poly_const 1).add (poly_linear l)
    exact h.bilinear (h.bilinear (h.bilinear (poly_const x) (inputA e)) (inputB e)) (output e)

theorem rank (x : A →ₗ[ℂ] B →ₗ[ℂ] C) :
    finrank ℂ ((action e).d (e x)).range = finrank ℂ (LinearMap.range (tangent x)) := by
  change finrank ℂ (LinearMap.range
    (e.toLinearMap.comp ((tangent (e.symm (e x))).comp unbundle.toLinearMap))) = _
  rw [e.symm_apply_apply, LinearMap.range_comp, LinearMap.range_comp_of_range_eq_top _
    unbundle.range, LinearEquiv.finrank_map_eq]

theorem local_of_unit {g : P} (hu : IsUnit g) {R S : A →ₗ[ℂ] B →ₗ[ℂ] C}
    (he : imageBy R (unbundle g) = S) : LocalEquiv R S := by
  subst S
  obtain ⟨hp,h⟩ := Prod.isUnit_iff.mp hu
  obtain ⟨hq,hf⟩ := Prod.isUnit_iff.mp h
  have hp' : IsUnit (unbundle g).1 :=
    hp.unop.map (Module.End.toContinuousLinearMap (𝕜 := ℂ) A).symm
  have hq' : IsUnit (unbundle g).2.1 :=
    hq.unop.map (Module.End.toContinuousLinearMap (𝕜 := ℂ) B).symm
  have hf' : IsUnit (unbundle g).2.2 :=
    hf.map (Module.End.toContinuousLinearMap (𝕜 := ℂ) C).symm
  let p := LinearEquiv.ofBijective _ ((Module.End.isUnit_iff _).mp hp')
  let q := LinearEquiv.ofBijective _ ((Module.End.isUnit_iff _).mp hq')
  let f := LinearEquiv.ofBijective _ ((Module.End.isUnit_iff _).mp hf')
  refine ⟨p.symm,q.symm,f,fun a b => ?_⟩
  change f (R a b) = f (R (p (p.symm a)) (q (q.symm b)))
  rw [p.apply_symm_apply, q.apply_symm_apply]

theorem of_rank_normed (R S : A →ₗ[ℂ] B →ₗ[ℂ] C) (h : Degenerates R S)
    (hr : finrank ℂ (LinearMap.range (tangent R)) = finrank ℂ (LinearMap.range (tangent S))) :
    LocalEquiv R S := by
  let d := (Module.finBasis ℂ (A →ₗ[ℂ] B →ₗ[ℂ] C)).equivFun
  have h' : d S ∈ closure (Set.range (fun g => (action d).act g (d R))) := by
    refine closure_mono ?_ (h.mem_closure d)
    rintro _ ⟨g,rfl⟩
    refine ⟨unbundle.symm g,?_⟩
    change transform d (unbundle.symm g) (d R) = d (imageBy R g)
    rw [transform_eq, LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply]
  obtain ⟨g,hg,he⟩ := (action d).same_orbit h' (by rw [rank, rank, hr])
  apply local_of_unit hg
  apply d.injective
  change transform d g (d R) = d S at he
  rwa [transform_eq, LinearEquiv.symm_apply_apply] at he

end ATG.Cancellation.LocalAction

namespace ATG.Cancellation

open Module

variable {A B C : Type}
  [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
  [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
  [AddCommGroup C] [Module ℂ C] [FiniteDimensional ℂ C]

/-- The rank test for arbitrary three-leg tensors. -/
theorem Degenerates.localEquiv_of_rank {R S : A →ₗ[ℂ] B →ₗ[ℂ] C} (h : Degenerates R S)
    (hr : finrank ℂ (LinearMap.range (tangent R)) = finrank ℂ (LinearMap.range (tangent S))) :
    LocalEquiv R S := by
  let a := (Module.finBasis ℂ A).equivFun
  let b := (Module.finBasis ℂ B).equivFun
  let c := (Module.finBasis ℂ C).equivFun
  let : NormedAddCommGroup A := NormedAddCommGroup.induced A _ a a.injective
  let : NormedSpace ℂ A := NormedSpace.induced ℂ A _ a
  let : NormedAddCommGroup B := NormedAddCommGroup.induced B _ b b.injective
  let : NormedSpace ℂ B := NormedSpace.induced ℂ B _ b
  let : NormedAddCommGroup C := NormedAddCommGroup.induced C _ c c.injective
  let : NormedSpace ℂ C := NormedSpace.induced ℂ C _ c
  exact LocalAction.of_rank_normed R S h hr

/-- At equal component count, degeneration already implies local equivalence,
including catalysts with unused directions. -/
theorem mixed_local_of_degenerates {I V : Type} [Fintype I] [AddCommGroup V]
    [Module ℂ V] [FiniteDimensional ℂ V] {X Y : I → V} {R : A →ₗ[ℂ] B →ₗ[ℂ] C}
    (hx : Simple X) (hy : Simple Y)
    (hsx : Submodule.span ℂ (Set.range X) = ⊤) (hsy : Submodule.span ℂ (Set.range Y) = ⊤)
    (hc : finrank ℂ (lineAlgebra X) = finrank ℂ (lineAlgebra Y))
    (h : Degenerates (mixed X R) (mixed Y R)) : LocalEquiv (mixed X R) (mixed Y R) :=
  h.localEquiv_of_rank (tangent_rank_eq hx hy hsx hsy hc R)

end ATG.Cancellation
