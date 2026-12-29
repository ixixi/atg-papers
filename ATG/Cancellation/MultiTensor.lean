module

public import ATG.Cancellation.Mixed
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.RingTheory.TensorProduct.Finite

/-! A three-leg tensor acts bilinearly. Arbitrary maps on the dual factors
correspond to precomposition, including when the maps are singular. -/

@[expose] public section
noncomputable section
namespace ATG.Cancellation

open Module
open scoped TensorProduct

variable {𝕜 I V A B C : Type} [Field 𝕜]
  [AddCommGroup V] [Module 𝕜 V] [AddCommGroup A] [Module 𝕜 A]
  [AddCommGroup B] [Module 𝕜 B] [AddCommGroup C] [Module 𝕜 C]

abbrev ThreeTensor (𝕜 A B C : Type) [Field 𝕜] [AddCommGroup A] [Module 𝕜 A]
    [AddCommGroup B] [Module 𝕜 B] [AddCommGroup C] [Module 𝕜 C] :=
  (Dual 𝕜 A ⊗[𝕜] Dual 𝕜 B) ⊗[𝕜] C

/-- Evaluation of a tensor on two inputs, linear in the tensor. -/
def tensorEval : ThreeTensor 𝕜 A B C →ₗ[𝕜] A →ₗ[𝕜] B →ₗ[𝕜] C :=
  TensorProduct.lift (TensorProduct.lift (LinearMap.mk₂ 𝕜
    (fun (l : Dual 𝕜 A) (m : Dual 𝕜 B) =>
      ((LinearMap.smulRightₗ l).comp (LinearMap.smulRightₗ m) :
        C →ₗ[𝕜] A →ₗ[𝕜] B →ₗ[𝕜] C))
    (by intros; ext; simp)
    (by intros; ext; simp)
    (by intros; ext; simp [smul_add])
    (by
      intro r l m
      ext c a b
      change l a • (r * m b) • c = r • l a • m b • c
      rw [mul_smul, smul_comm (l a) r])))

@[simp] theorem tensorEval_pure (l : Dual 𝕜 A) (m : Dual 𝕜 B) (c : C) (a : A) (b : B) :
    tensorEval ((l ⊗ₜ[𝕜] m) ⊗ₜ[𝕜] c) a b = (l a * m b) • c := by
  change l a • m b • c = _
  rw [mul_smul]

variable (𝕜) in
/-- The usual diagonal labelled tensor in the coordinate dual bases. -/
def labelTensor [Fintype I] (X : I → V) :
    ThreeTensor 𝕜 (I → 𝕜) (I → 𝕜) V :=
  ∑ i, (LinearMap.proj i ⊗ₜ[𝕜] LinearMap.proj i) ⊗ₜ[𝕜] X i

@[simp] theorem tensorEval_label [Fintype I] (X : I → V) :
    tensorEval (labelTensor 𝕜 X) = labelledOver 𝕜 X := by
  ext a b
  simp [labelTensor, labelledOver, LinearMap.sum_apply]

def tensorImage (p : End 𝕜 (Dual 𝕜 A)) (q : End 𝕜 (Dual 𝕜 B)) (f : End 𝕜 C) :
    End 𝕜 (ThreeTensor 𝕜 A B C) :=
  TensorProduct.map (TensorProduct.map p q) f

theorem tensorEval_image (z : ThreeTensor 𝕜 A B C) (p : End 𝕜 (Dual 𝕜 A))
    (q : End 𝕜 (Dual 𝕜 B)) (f : End 𝕜 C) (a a' : A) (b b' : B)
    (hp : ∀ l, p l a = l a') (hq : ∀ m, q m b = m b') :
    tensorEval (tensorImage p q f z) a b = f (tensorEval z a' b') := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp [hx,hy]
  | tmul t c =>
    induction t using TensorProduct.inductionOn with
    | add x y hx hy => simp [TensorProduct.add_tmul,hx,hy]
    | tmul l m => simp [tensorImage,hp,hq]

variable [FiniteDimensional 𝕜 A]

/-- The transpose with respect to dual evaluation, defined even over finite fields. -/
theorem exists_transpose (p : End 𝕜 (Dual 𝕜 A)) :
    ∃ u : End 𝕜 A, ∀ l a, p l a = l (u a) := by
  let B := finBasis 𝕜 A
  refine ⟨∑ i, (p (B.coord i)).smulRight (B i),fun l a => ?_⟩
  have hl : ∑ i, l (B i) • B.coord i = l := by
    apply B.ext
    intro j
    simp
  conv_lhs => rw [← hl]
  simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,
    LinearMap.smulRight_apply,smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem exists_transpose_equiv (p : Dual 𝕜 A ≃ₗ[𝕜] Dual 𝕜 A) :
    ∃ u : A ≃ₗ[𝕜] A, ∀ l a, p l a = l (u a) := by
  obtain ⟨u,h⟩ := exists_transpose p.toLinearMap
  have hi : Function.Injective u := by
    intro a b he
    by_contra hn
    obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one 𝕜 (sub_ne_zero.mpr hn)
    obtain ⟨m,rfl⟩ := p.surjective l
    rw [map_sub,show p m a = m (u a) from h _ _,show p m b = m (u b) from h _ _, he,sub_self] at hl
    exact zero_ne_one hl
  exact ⟨LinearEquiv.ofBijective u ⟨hi,LinearMap.surjective_of_injective hi⟩,h⟩

variable [FiniteDimensional 𝕜 B]

theorem tensorEval_surjective :
    Function.Surjective (tensorEval (𝕜 := 𝕜) (A := A) (B := B) (C := C)) := by
  let E := finBasis 𝕜 A
  let D := finBasis 𝕜 B
  intro R
  refine ⟨∑ i, ∑ j, (E.coord i ⊗ₜ[𝕜] D.coord j) ⊗ₜ[𝕜] R (E i) (D j),?_⟩
  apply E.ext
  intro i
  apply D.ext
  intro j
  simp [LinearMap.sum_apply,Finsupp.single_apply,ite_smul]

variable [FiniteDimensional 𝕜 C]

theorem tensorEval_bijective :
    Function.Bijective (tensorEval (𝕜 := 𝕜) (A := A) (B := B) (C := C)) := by
  have hd : finrank 𝕜 (ThreeTensor 𝕜 A B C) = finrank 𝕜 (A →ₗ[𝕜] B →ₗ[𝕜] C) := by
    simp only [ThreeTensor, Dual, Module.finrank_tensorProduct, Module.finrank_linearMap,
      Module.finrank_self, mul_one, mul_assoc]
  refine ⟨?_, tensorEval_surjective⟩
  let _ : AddCommGroup (ThreeTensor 𝕜 A B C) := Module.addCommMonoidToAddCommGroup 𝕜
  have h := LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (K := 𝕜) (V := ThreeTensor 𝕜 A B C) (V₂ := A →ₗ[𝕜] B →ₗ[𝕜] C)
    hd (f := tensorEval)
  exact h.mpr tensorEval_surjective

def tensorBilinear :
    ThreeTensor 𝕜 A B C ≃ₗ[𝕜] (A →ₗ[𝕜] B →ₗ[𝕜] C) :=
  LinearEquiv.ofBijective tensorEval tensorEval_bijective

theorem tensorEval_ne_zero {z : ThreeTensor 𝕜 A B C} :
    tensorEval z ≠ 0 ↔ z ≠ 0 := by
  rw [Ne, Ne, ← map_zero (tensorEval (𝕜 := 𝕜) (A := A) (B := B) (C := C)),
    tensorEval_bijective.1.eq_iff]

def TensorLocalEquiv (z w : ThreeTensor 𝕜 A B C) : Prop :=
  ∃ (p : Dual 𝕜 A ≃ₗ[𝕜] Dual 𝕜 A) (q : Dual 𝕜 B ≃ₗ[𝕜] Dual 𝕜 B)
    (f : C ≃ₗ[𝕜] C), tensorImage p.toLinearMap q.toLinearMap f.toLinearMap z = w

/-- The three factors may be transformed by arbitrary invertible linear maps. -/
theorem tensorLocalEquiv_iff (z w : ThreeTensor 𝕜 A B C) :
    TensorLocalEquiv z w ↔ LocalEquiv (tensorEval z) (tensorEval w) := by
  constructor
  · rintro ⟨p,q,f,rfl⟩
    obtain ⟨u,hu⟩ := exists_transpose_equiv p
    obtain ⟨v,hv⟩ := exists_transpose_equiv q
    refine ⟨u.symm,v.symm,f,fun a b => ?_⟩
    exact (tensorEval_image z p.toLinearMap q.toLinearMap f.toLinearMap (u.symm a) a (v.symm b) b
      (fun l => (hu l _).trans (congrArg l (u.apply_symm_apply a)))
      (fun m => (hv m _).trans (congrArg m (v.apply_symm_apply b)))).symm
  · rintro ⟨p,q,f,h⟩
    refine ⟨p.symm.dualMap,q.symm.dualMap,f,tensorEval_bijective.1 ?_⟩
    ext a b
    rw [tensorEval_image _ _ _ _ a (p.symm a) b (q.symm b) (by intro; rfl) (by intro; rfl)]
    change f _ = _
    rw [h,p.apply_symm_apply,q.apply_symm_apply]

end ATG.Cancellation
