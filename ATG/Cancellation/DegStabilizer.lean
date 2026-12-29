module

public import ATG.Cancellation.Mixed
public import ATG.Cancellation.DegComponents
public import Mathlib.RingTheory.TensorProduct.Finite

/-! Infinitesimal stabilizers without removing unused catalyst directions. -/

@[expose] public section
noncomputable section
namespace ATG.Cancellation

open Module
open scoped TensorProduct

variable {I V A B C : Type}
  [AddCommGroup V] [Module ℂ V] [AddCommGroup A] [Module ℂ A]
  [AddCommGroup B] [Module ℂ B] [AddCommGroup C] [Module ℂ C]

abbrev Changes (A B C : Type) [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [AddCommGroup C] [Module ℂ C] := End ℂ A × End ℂ B × End ℂ C

/-- Infinitesimal change on the first two (dual) legs. -/
def onInputs (R : A →ₗ[ℂ] B →ₗ[ℂ] C) : Changes A B C →ₗ[ℂ] A →ₗ[ℂ] B →ₗ[ℂ] C where
  toFun g := R.comp g.1 + R.compl₂ g.2.1
  map_add' _ _ := by ext; simp [add_add_add_comm]
  map_smul' _ _ := by ext; simp [smul_add]

theorem onInputs_apply (R : A →ₗ[ℂ] B →ₗ[ℂ] C) (g : Changes A B C) (a : A) (b : B) :
    onInputs R g a b = R (g.1 a) b + R a (g.2.1 b) := rfl

/-- The differential of the orbit parametrization at the identity. -/
def tangent (R : A →ₗ[ℂ] B →ₗ[ℂ] C) : Changes A B C →ₗ[ℂ] A →ₗ[ℂ] B →ₗ[ℂ] C where
  toFun g := onInputs R g + R.compr₂ g.2.2
  map_add' _ _ := by ext; simp [add_add_add_comm]
  map_smul' _ _ := by ext; simp [smul_add]

theorem tangent_apply (R : A →ₗ[ℂ] B →ₗ[ℂ] C) (g : Changes A B C) (a : A) (b : B) :
    tangent R g a b = R (g.1 a) b + R a (g.2.1 b) + g.2.2 (R a b) := rfl

/-- Third-leg effects attained inside the catalyst stabilizer, recorded up to sign. -/
def effects (R : A →ₗ[ℂ] B →ₗ[ℂ] C) : Submodule ℂ (A →ₗ[ℂ] B →ₗ[ℂ] C) :=
  (LinearMap.ker (tangent R)).map (onInputs R)

namespace Stab

theorem independent_terms {x y : V} {u v : C} (hx : ∀ c : ℂ, x ≠ c • y)
    (hy : y ≠ 0) (h : x ⊗ₜ[ℂ] u + y ⊗ₜ[ℂ] v = 0) : u = 0 ∧ v = 0 := by
  have eq (l : Dual ℂ C) : l u • x + l v • y = 0 := by
    have e := congrArg ((TensorProduct.rid ℂ V).toLinearMap.comp
      (TensorProduct.map (LinearMap.id : V →ₗ[ℂ] V) l)) h
    simpa using e
  have hu : u = 0 := by
    by_contra hn
    obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one ℂ hn
    exact hx (-(l v)) (by simpa [hl, neg_smul] using eq_neg_of_add_eq_zero_left (eq l))
  refine ⟨hu, ?_⟩
  by_contra hn
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one ℂ hn
  exact hy (by simpa [hu,hl] using eq l)

variable [Fintype I] [DecidableEq I]

theorem mixed_single_right (X : I → V) (R : A →ₗ[ℂ] B →ₗ[ℂ] C)
    (a : I → A) (j : I) (b : B) :
    mixed X R a (Pi.single j b) = X j ⊗ₜ[ℂ] R (a j) b := by
  rw [mixed_apply, Finset.sum_eq_single j]
  · simp
  · intro i _ hi
    simp [Pi.single_eq_of_ne hi]
  · simp

theorem mixed_single_left (X : I → V) (R : A →ₗ[ℂ] B →ₗ[ℂ] C)
    (i : I) (a : A) (b : I → B) :
    mixed X R (Pi.single i a) b = X i ⊗ₜ[ℂ] R a (b i) := by
  rw [mixed_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

variable (X : I → V) (R : A →ₗ[ℂ] B →ₗ[ℂ] C)
local notation "G" => Changes (I → A) (I → B) (V ⊗[ℂ] C)

/-- The effects of the two diagonal blocks for a point. -/
def diag (i : I) : G →ₗ[ℂ] A →ₗ[ℂ] B →ₗ[ℂ] C where
  toFun g := R.comp ((LinearMap.proj i).comp (g.1.comp (LinearMap.single ℂ _ i))) +
    R.compl₂ ((LinearMap.proj i).comp (g.2.1.comp (LinearMap.single ℂ _ i)))
  map_add' _ _ := by ext; simp [add_add_add_comm]
  map_smul' _ _ := by ext; simp [smul_add]

omit [Fintype I] in
theorem diag_apply (i : I) (g : G) (a : A) (b : B) :
    diag R i g a b = R (g.1 (Pi.single i a) i) b + R a (g.2.1 (Pi.single i b) i) := rfl

theorem diagonal_equation {g : G} (hg : g ∈ LinearMap.ker (tangent (mixed X R)))
    (i : I) (a : A) (b : B) :
    X i ⊗ₜ[ℂ] diag R i g a b + g.2.2 (X i ⊗ₜ[ℂ] R a b) = 0 := by
  have h := LinearMap.congr_fun
    (LinearMap.congr_fun (LinearMap.mem_ker.mp hg) (Pi.single i a)) (Pi.single i b)
  simpa only [tangent_apply, mixed_single_right, mixed_single_left, Pi.single_eq_same,
    LinearMap.zero_apply, diag_apply, TensorProduct.tmul_add] using h

theorem diagonal_mem (hx : Simple X) {g : G} (hg : g ∈ LinearMap.ker (tangent (mixed X R)))
    (i : I) : diag R i g ∈ effects R := by
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one ℂ (hx.1 i)
  let proj : V ⊗[ℂ] C →ₗ[ℂ] C :=
    (TensorProduct.lid ℂ C).toLinearMap.comp (TensorProduct.map l LinearMap.id)
  let lift := TensorProduct.mk ℂ V C (X i)
  refine ⟨((LinearMap.proj i).comp (g.1.comp (LinearMap.single ℂ _ i)),
    (LinearMap.proj i).comp (g.2.1.comp (LinearMap.single ℂ _ i)),
    proj.comp (g.2.2.comp lift)), ?_, rfl⟩
  apply LinearMap.mem_ker.mpr
  ext a b
  change diag R i g a b + proj (g.2.2 (X i ⊗ₜ[ℂ] R a b)) = 0
  have h := congrArg proj (diagonal_equation X R hg i a b)
  rw [map_add, map_zero] at h
  simpa only [proj, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply,
    LinearEquiv.coe_toLinearMap, TensorProduct.lid_tmul, hl, one_smul] using h

theorem diagonal_constant {g : G} (hg : g ∈ LinearMap.ker (tangent (mixed X R)))
    {i j : I} (hij : columnClass X i = columnClass X j) : diag R i g = diag R j g := by
  ext a b
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro l
  let proj : V ⊗[ℂ] C →ₗ[ℂ] V :=
    (TensorProduct.rid ℂ V).toLinearMap.comp (TensorProduct.map LinearMap.id l)
  let lift := (TensorProduct.mk ℂ V C).flip (R a b)
  have hm : (fun k => l (diag R k g a b)) ∈ lineAlgebra X := by
    refine ⟨-(proj.comp (g.2.2.comp lift)), fun k => ?_⟩
    change -proj (g.2.2 (X k ⊗ₜ[ℂ] R a b)) = _
    have h := congrArg proj (diagonal_equation X R hg k a b)
    rw [map_add, map_zero] at h
    have h' := (eq_neg_of_add_eq_zero_left h).symm
    simpa only [proj, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply,
      LinearEquiv.coe_toLinearMap, TensorProduct.rid_tmul] using h'
  rw [map_sub, sub_eq_zero]
  exact columnClass_eq.mp hij _ hm

/-- Record the common effect on each component. -/
def record (hx : Simple X) :
    LinearMap.ker (tangent (mixed X R)) →ₗ[ℂ] (ColumnClass X → effects R) where
  toFun g q := ⟨diag R q.out g.val, diagonal_mem X R hx g.property q.out⟩
  map_add' g h := by funext q; apply Subtype.ext; exact map_add (diag R q.out) g.val h.val
  map_smul' c g := by funext q; apply Subtype.ext; exact map_smul (diag R q.out) c g.val

theorem record_surjective (hx : Simple X) : Function.Surjective (record X R hx) := by
  classical
  intro f
  have hw (q : ColumnClass X) :
      ∃ h ∈ LinearMap.ker (tangent R), onInputs R h = (f q).val := (f q).property
  choose h hh he using hw
  have hproj (q : ColumnClass X) : ∃ p : V →ₗ[ℂ] V, ∀ i,
      p (X i) = (if columnClass X i = q then (1 : ℂ) else 0) • X i :=
    lineAlgebra_indicator X q
  choose p hp using hproj
  let g : G := (LinearMap.pi (fun i => (h (columnClass X i)).1.comp (LinearMap.proj i)),
    LinearMap.pi (fun i => (h (columnClass X i)).2.1.comp (LinearMap.proj i)),
    ∑ q, TensorProduct.map (p q) (h q).2.2)
  have hs (i : I) (c : C) : g.2.2 (X i ⊗ₜ[ℂ] c) =
      X i ⊗ₜ[ℂ] ((h (columnClass X i)).2.2 c) := by
    simp [g, LinearMap.sum_apply, hp, ite_smul, TensorProduct.ite_tmul]
  have hg : g ∈ LinearMap.ker (tangent (mixed X R)) := by
    rw [LinearMap.mem_ker]
    apply LinearMap.ext; intro a; apply LinearMap.ext; intro b
    rw [tangent_apply, mixed_apply, mixed_apply, mixed_apply, map_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro i _
    rw [hs, ← TensorProduct.tmul_add, ← TensorProduct.tmul_add]
    change X i ⊗ₜ[ℂ] tangent R (h (columnClass X i)) (a i) (b i) = 0
    simp [LinearMap.mem_ker.mp (hh _)]
  refine ⟨⟨g,hg⟩, ?_⟩
  funext q
  apply Subtype.ext
  change diag R q.out g = (f q).val
  rw [← he q]
  ext a b
  simp [diag_apply, g, columnClass_out, onInputs_apply]

theorem off_diagonal (hx : Simple X) {g : G}
    (hg : g ∈ LinearMap.ker (tangent (mixed X R))) (i j : I) (hij : i ≠ j) (a : A) (b : B) :
    R (g.1 (Pi.single i a) j) b = 0 ∧ R a (g.2.1 (Pi.single j b) i) = 0 := by
  have h := LinearMap.congr_fun
    (LinearMap.congr_fun (LinearMap.mem_ker.mp hg) (Pi.single i a)) (Pi.single j b)
  apply independent_terms (hx.2 j i hij.symm) (hx.1 i)
  simpa only [tangent_apply, mixed_single_right, mixed_single_left, Pi.single_eq_of_ne hij.symm, map_zero, LinearMap.zero_apply, TensorProduct.tmul_zero, add_zero] using h

theorem kernel_diag_zero (hx : Simple X) {g : G}
    (hg : g ∈ LinearMap.ker (tangent (mixed X R)))
    (hz : record X R hx ⟨g,hg⟩ = 0) (i : I) : diag R i g = 0 := by
  rw [← diagonal_constant X R hg (columnClass_out X (columnClass X i))]
  exact congrArg Subtype.val (congrFun hz (columnClass X i))

theorem kernel_output_zero (hspan : Submodule.span ℂ (Set.range X) = ⊤)
    {g : G} (hg : g ∈ LinearMap.ker (tangent (mixed X R))) (hz : ∀ i, diag R i g = 0)
    (v : V) (a : A) (b : B) : g.2.2 (v ⊗ₜ[ℂ] R a b) = 0 := by
  have hv : v ∈ Submodule.span ℂ (Set.range X) := by rw [hspan]; exact Submodule.mem_top
  induction hv using Submodule.span_induction with
  | mem x h =>
    obtain ⟨i,rfl⟩ := h
    simpa [hz] using diagonal_equation X R hg i a b
  | zero => simp
  | add x y _ _ hx hy => simp [TensorProduct.add_tmul,hx,hy]
  | smul c x _ hx => simp [TensorProduct.smul_tmul,hx]

theorem transfer_kernel (hx : Simple X) (hspan : Submodule.span ℂ (Set.range X) = ⊤)
    {g : G} (hg : g ∈ LinearMap.ker (tangent (mixed X R)))
    (hz : ∀ i, diag R i g = 0) (Y : I → V) : g ∈ LinearMap.ker (tangent (mixed Y R)) := by
  rw [LinearMap.mem_ker]
  apply LinearMap.pi_ext
  intro i a
  apply LinearMap.pi_ext
  intro j b
  rw [tangent_apply, mixed_single_right, mixed_single_left, mixed_single_right,
    kernel_output_zero X R hspan hg hz, add_zero, LinearMap.zero_apply, LinearMap.zero_apply]
  by_cases hij : i = j
  · subst j
    rw [← TensorProduct.tmul_add, ← diag_apply R i g a b, hz]
    simp
  · obtain ⟨h1,h2⟩ := off_diagonal X R hx hg i j hij a b
    simp [h1,h2]

/-- Embed the residual kernel in a common space of triples. -/
def residual (hx : Simple X) : LinearMap.ker (record X R hx) →ₗ[ℂ] G :=
  (LinearMap.ker (tangent (mixed X R))).subtype.comp (LinearMap.ker (record X R hx)).subtype

theorem residual_le (hx : Simple X) (hspan : Submodule.span ℂ (Set.range X) = ⊤)
    {Y : I → V} (hy : Simple Y) :
    LinearMap.range (residual X R hx) ≤ LinearMap.range (residual Y R hy) := by
  rintro _ ⟨⟨⟨g,hg⟩,hr⟩,rfl⟩
  have hz := kernel_diag_zero X R hx hg (LinearMap.mem_ker.mp hr)
  refine ⟨⟨⟨g,transfer_kernel X R hx hspan hg hz Y⟩,?_⟩,rfl⟩
  rw [LinearMap.mem_ker]
  funext q
  exact Subtype.ext (hz q.out)

variable [FiniteDimensional ℂ A] [FiniteDimensional ℂ B] [FiniteDimensional ℂ C]
  [FiniteDimensional ℂ V]

theorem function_dimension (J E : Type) [Fintype J] [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E] :
    finrank ℂ (J → E) = Fintype.card J * finrank ℂ E := by
  rw [Module.finrank_pi_fintype ℂ (M := fun _ : J => E)]
  simp

theorem dimension (hx : Simple X) :
    finrank ℂ (LinearMap.ker (tangent (mixed X R))) =
    finrank ℂ (lineAlgebra X) * finrank ℂ (effects R) +
    finrank ℂ (LinearMap.range (residual X R hx)) := by
  classical
  have hi : Function.Injective (residual X R hx) :=
    fun _ _ h => Subtype.ext (Subtype.ext h)
  rw [LinearMap.finrank_range_of_inj hi, ← LinearMap.finrank_range_add_finrank_ker (K := ℂ) (V := LinearMap.ker (tangent (mixed X R)))
      (V₂ := ColumnClass X → effects R) (record X R hx),
    LinearMap.range_eq_top.mpr (record_surjective X R hx), finrank_top, lineAlgebra_finrank,
    function_dimension (ColumnClass X) (effects R)]

end Stab

theorem tangent_rank_eq [Fintype I] [FiniteDimensional ℂ A] [FiniteDimensional ℂ B]
    [FiniteDimensional ℂ C] [FiniteDimensional ℂ V] {X Y : I → V}
    (hx : Simple X) (hy : Simple Y)
    (hsx : Submodule.span ℂ (Set.range X) = ⊤) (hsy : Submodule.span ℂ (Set.range Y) = ⊤)
    (hc : finrank ℂ (lineAlgebra X) = finrank ℂ (lineAlgebra Y)) (R : A →ₗ[ℂ] B →ₗ[ℂ] C) :
    finrank ℂ (LinearMap.range (tangent (mixed X R))) =
    finrank ℂ (LinearMap.range (tangent (mixed Y R))) := by
  classical
  have hres := le_antisymm (Stab.residual_le X R hx hsx hy) (Stab.residual_le Y R hy hsy hx)
  have hker : finrank ℂ (LinearMap.ker (tangent (mixed X R))) =
      finrank ℂ (LinearMap.ker (tangent (mixed Y R))) := by
    rw [Stab.dimension X R hx, Stab.dimension Y R hy, hc, hres]
  have h1 := LinearMap.finrank_range_add_finrank_ker (K := ℂ) (tangent (mixed X R))
  rw [hker] at h1
  exact Nat.add_right_cancel (h1.trans (LinearMap.finrank_range_add_finrank_ker (K := ℂ) (tangent (mixed Y R))).symm)

end ATG.Cancellation
