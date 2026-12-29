module

public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Analysis.Analytic.Polynomial
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.Algebra.Polynomial.Roots

/-! Finite generic slices of the closure of a polynomial parametrization. -/

@[expose] public section
noncomputable section
namespace ATG.Cancellation.Slice

open Module MvPolynomial Set Filter
open scoped Topology

variable {ι : Type} [Fintype ι]

section PolynomialMaps
variable {E F H : Type} [AddCommGroup E] [Module ℂ E]
  [AddCommGroup F] [Module ℂ F] [AddCommGroup H] [Module ℂ H]

/-- Every scalar coordinate is a polynomial in the parameters. -/
def Poly (g : (ι → ℂ) → E) : Prop :=
  ∀ c : E →ₗ[ℂ] ℂ, ∃ p : MvPolynomial ι ℂ, ∀ t, aeval t p = c (g t)

omit [Fintype ι] in
theorem poly_const (x : E) : Poly (ι := ι) (fun _ => x) :=
  fun l => ⟨C (l x), fun t => by simp⟩

theorem poly_linear (f : (ι → ℂ) →ₗ[ℂ] E) : Poly f := by
  classical
  intro l
  let b := Pi.basisFun ℂ ι
  refine ⟨∑ i, X i * C (l (f (b i))), fun t => ?_⟩
  conv_rhs => rw [← b.sum_equivFun t]
  simp [b, map_sum]

omit [Fintype ι] in
theorem Poly.add {f g : (ι → ℂ) → E} (hf : Poly f) (hg : Poly g) :
    Poly (fun t => f t + g t) := by
  intro l
  obtain ⟨p,hp⟩ := hf l
  obtain ⟨q,hq⟩ := hg l
  exact ⟨p + q, fun t => by rw [map_add, hp, hq, map_add]⟩

omit [Fintype ι] in
theorem Poly.linear {f : (ι → ℂ) → E} (hf : Poly f) (l : E →ₗ[ℂ] F) :
    Poly (fun t => l (f t)) := fun c => hf (c.comp l)

omit [Fintype ι] in
theorem Poly.bilinear [FiniteDimensional ℂ E] {f : (ι → ℂ) → E} {g : (ι → ℂ) → F}
    (hf : Poly f) (hg : Poly g) (m : E →ₗ[ℂ] F →ₗ[ℂ] H) :
    Poly (fun t => m (f t) (g t)) := by
  intro l
  let b := Module.finBasis ℂ E
  choose p hp using fun i => hf (b.coord i)
  choose q hq using fun i => hg (l.comp (m (b i)))
  refine ⟨∑ i, p i * q i, fun t => ?_⟩
  conv_rhs => dsimp only; rw [← b.sum_repr (f t)]
  simp only [map_sum, map_mul, hp, hq, LinearMap.sum_apply, LinearMap.comp_apply,
    Module.Basis.coord_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]

theorem relation {g : (ι → ℂ) → E} (hg : Poly g) (π : E →ₗ[ℂ] ι → ℂ) (c : E →ₗ[ℂ] ℂ) :
    ∃ p : MvPolynomial (Option ι) ℂ, p ≠ 0 ∧ ∀ t,
      aeval (fun i => Option.elim i (c (g t)) (π (g t))) p = 0 := by
  classical
  let z : Option ι → E →ₗ[ℂ] ℂ :=
    fun i => Option.elim i c (fun j => (LinearMap.proj j).comp π)
  choose q hq using fun i => hg (z i)
  have h : ¬ AlgebraicIndependent ℂ q := by
    intro h
    have hh := h.cardinalMk_le_trdeg
    simp [MvPolynomial.trdeg_of_isDomain, Cardinal.mk_fintype] at hh
  rw [algebraicIndependent_iff] at h
  push Not at h
  obtain ⟨p,hp,hne⟩ := h
  refine ⟨p,hne,fun t => ?_⟩
  have H := congrArg (aeval t : MvPolynomial ι ℂ →ₐ[ℂ] ℂ) hp
  rw [comp_aeval_apply, map_zero] at H
  have e : (fun i => aeval t (q i)) =
      (fun i => Option.elim i (c (g t)) (π (g t))) := by
    funext i
    rw [hq]
    cases i <;> rfl
  rwa [e] at H

end PolynomialMaps

theorem specialization {p : MvPolynomial (Option ι) ℂ} (hp : p ≠ 0)
    {s : Set (ι → ℂ)} {v : ι → ℂ} (hs : s ∈ 𝓝 v) :
    ∃ w ∈ s, (Polynomial.map (eval w) (optionEquivLeft ℂ ι p)) ≠ 0 := by
  by_contra! h
  apply hp
  apply MvPolynomial.funext
  intro y
  let f := fun w : ι → ℂ => fun i : Option ι => Option.elim i (y none) w
  have ha : AnalyticOnNhd ℂ (fun w => aeval (f w) p) univ := by
    refine AnalyticOnNhd.aeval_mvPolynomial ?_ p
    rintro (_|i)
    · exact analyticOnNhd_const
    · exact (ContinuousLinearMap.proj i : (ι → ℂ) →L[ℂ] ℂ).analyticOnNhd _
  have hz : (fun w => aeval (f w) p) =ᶠ[𝓝 v] 0 := by
    filter_upwards [hs] with w hw
    change eval (fun i => Option.elim i (y none) w) p = 0
    rw [optionEquivLeft_elim_eval, h w hw, Polynomial.eval_zero]
  have he := congrFun (ha.eq_of_eventuallyEq analyticOnNhd_const hz) (y ∘ some)
  have hy : f (y ∘ some) = y := by funext i; cases i <;> rfl
  rw [hy] at he
  rw [map_zero]
  exact he

variable {E : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]

theorem finite_fiber (S : Set E) (π : E →ₗ[ℂ] ι → ℂ)
    (h : ∀ c : E →ₗ[ℂ] ℂ, ∃ p : MvPolynomial (Option ι) ℂ,
      p ≠ 0 ∧ ∀ z ∈ S, aeval (fun i => Option.elim i (c z) (π z)) p = 0)
    {s : Set (ι → ℂ)} {v : ι → ℂ} (hs : s ∈ 𝓝 v) :
    ∃ w ∈ s, {z ∈ S | π z = w}.Finite := by
  classical
  let b := Module.finBasis ℂ E
  choose p hp hz using fun i => h (b.coord i)
  let P := ∏ i, p i
  have hn : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hp i
  obtain ⟨w,hw,hp'⟩ := specialization hn hs
  let Q := Polynomial.map (eval w) (optionEquivLeft ℂ ι P)
  let R := {x : ℂ | Q.IsRoot x}
  have : Finite R := Polynomial.finite_setOfPred_isRoot hp'
  let Z := {z ∈ S | π z = w}
  have root (z : Z) (j : Fin (finrank ℂ E)) : b.coord j z.val ∈ R := by
    change Polynomial.eval _ (Polynomial.map _ (optionEquivLeft ℂ ι P)) = 0
    rw [← optionEquivLeft_elim_eval, ← z.property.2]
    unfold P
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (hz j z.val z.property.1)
  let F : Z → Fin (finrank ℂ E) → R := fun z j => ⟨_,root z j⟩
  refine ⟨w,hw,Finite.of_injective F ?_⟩
  intro u v huv
  apply Subtype.ext
  apply b.equivFun.injective
  funext j
  exact congrArg Subtype.val (congrFun huv j)

end ATG.Cancellation.Slice
