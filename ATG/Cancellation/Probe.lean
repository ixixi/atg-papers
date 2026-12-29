module

public import ATG.Cancellation.Basic
public import Mathlib.Algebra.CharZero.Infinite
public import Mathlib.Algebra.Module.Submodule.Union
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi

/-! Linear tests on tuples of tensor-product subspaces. -/

@[expose] public section

noncomputable section

namespace ATG.Cancellation

open TensorProduct
open scoped Classical

variable {I J V C : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup C] [Module ℂ C]

/-- The linear map may be singular, but each scale factor is nonzero. -/
def Reaches (P Q : I → V) : Prop :=
  ∃ f : V →ₗ[ℂ] V, ∀ i, ∃ c : ℂ, c ≠ 0 ∧ f (P i) = c • Q i

/-- One simultaneous linear realization of an ordered tuple of incidences. -/
def Probe (Z P : I → V) (U : I → Submodule ℂ C) : Prop :=
  ∃ f : V →ₗ[ℂ] V ⊗[ℂ] C, ∀ i, ∃ u ∈ U i, u ≠ 0 ∧ f (Z i) = P i ⊗ₜ[ℂ] u

/-- Contraction in the second variable of a tensor product. -/
def contractRight (l : Module.Dual ℂ C) : V ⊗[ℂ] C →ₗ[ℂ] V :=
  (TensorProduct.rid ℂ V).toLinearMap.comp (TensorProduct.map LinearMap.id l)

@[simp] theorem contractRight_tmul (l : Module.Dual ℂ C) (x : V) (u : C) :
    contractRight l (x ⊗ₜ[ℂ] u) = l u • x := by
  simp [contractRight]

theorem pure_ne_zero {x : V} {u : C} (hx : x ≠ 0) (hu : u ≠ 0) :
    x ⊗ₜ[ℂ] u ≠ 0 := by
  obtain ⟨l, hl⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℂ)
    (fun _ : Unit ↦ u) (fun _ ↦ hu)
  intro he
  have bad := congrArg (contractRight (V := V) l) he
  rw [contractRight_tmul, map_zero] at bad
  exact smul_ne_zero (hl ()) hx bad

theorem probe_reaches [Fintype I] {Z P : I → V} {U : I → Submodule ℂ C}
    (h : Probe Z P U) : Reaches Z P := by
  obtain ⟨f, hf⟩ := h
  choose u _ hu he using hf
  obtain ⟨l, hl⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℂ) u hu
  exact ⟨(contractRight l).comp f, fun i ↦
    ⟨l (u i), hl i, by rw [LinearMap.comp_apply, he, contractRight_tmul]⟩⟩

theorem probe_post {Z P Q : I → V} {U : I → Submodule ℂ C}
    (h : Probe Z P U) (hr : Reaches P Q) : Probe Z Q U := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨g, hg⟩ := hr
  refine ⟨(TensorProduct.map g LinearMap.id).comp f, fun i ↦ ?_⟩
  obtain ⟨c, hc, he⟩ := hg i
  obtain ⟨u, hu, hn, ht⟩ := hf i
  refine ⟨c • u, (U i).smul_mem c hu, smul_ne_zero hc hn, ?_⟩
  rw [LinearMap.comp_apply, ht, map_tmul, LinearMap.id_apply, he, smul_tmul]

/-- Transport a test through a common invertible map of all the blocks. -/
theorem probe_transfer {Z P Q : I → V} {U W : I → Submodule ℂ C}
    (hp : ∀ i, P i ≠ 0) (hq : ∀ i, Q i ≠ 0)
    (e : V ⊗[ℂ] C ≃ₗ[ℂ] V ⊗[ℂ] C)
    (he : ∀ i, ((U i).map (TensorProduct.mk ℂ V C (P i))).map e.toLinearMap =
      (W i).map (TensorProduct.mk ℂ V C (Q i))) :
    Probe Z P U ↔ Probe Z Q W := by
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨e.toLinearMap.comp f, fun i ↦ ?_⟩
    obtain ⟨u, hu, hn, ht⟩ := hf i
    have mem : e (f (Z i)) ∈ (W i).map (TensorProduct.mk ℂ V C (Q i)) := by
      rw [← he]
      exact ⟨_, ⟨u, hu, ht.symm⟩, rfl⟩
    obtain ⟨w, hw, eq⟩ := mem
    refine ⟨w, hw, ?_, eq.symm⟩
    intro h0
    rw [h0, map_zero, ht, eq_comm] at eq
    exact pure_ne_zero (hp i) hn (e.map_eq_zero_iff.mp eq)
  · rintro ⟨f, hf⟩
    refine ⟨e.symm.toLinearMap.comp f, fun i ↦ ?_⟩
    obtain ⟨w, hw, hn, ht⟩ := hf i
    have mem : f (Z i) ∈ ((U i).map (TensorProduct.mk ℂ V C (P i))).map e.toLinearMap := by
      rw [he]
      exact ⟨w, hw, ht.symm⟩
    obtain ⟨v, ⟨u, hu, rfl⟩, eq⟩ := mem
    refine ⟨u, hu, ?_, e.symm_apply_eq.mpr eq.symm⟩
    intro h0
    rw [h0, map_zero, map_zero, ht] at eq
    exact pure_ne_zero (hq i) hn eq.symm

variable [Fintype I] [Fintype J]

/-- Number of choices of second-factor indices that pass a test. -/
def weight (U : J → Submodule ℂ C) (Z P : I → V) : ℕ :=
  ∑ j : I → J, if Probe Z P (U ∘ j) then 1 else 0

theorem weight_self [Nonempty J] (U : J → Submodule ℂ C) (hu : ∀ j, U j ≠ ⊥)
    (Z : I → V) : 0 < weight U Z Z := by
  let j := Classical.arbitrary J
  obtain ⟨u, hm, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hu j)
  have test : Probe Z Z (U ∘ fun _ ↦ j) :=
    ⟨(TensorProduct.mk ℂ V C).flip u, fun _ ↦ ⟨u, hm, hn, rfl⟩⟩
  exact lt_of_lt_of_le (show 0 < if Probe Z Z (U ∘ fun _ ↦ j) then (1 : ℕ) else 0 by
    rw [ite_eq_left test]; exact Nat.one_pos) (Finset.single_le_sum
      (f := fun j : I → J ↦ if Probe Z Z (U ∘ j) then 1 else 0)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _))

theorem weight_reaches (U : J → Submodule ℂ C) {P Q : I → V}
    (h : 0 < weight U P Q) : Reaches P Q := by
  unfold weight at h
  obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h.ne'
  exact probe_reaches (U := U ∘ j) (by by_contra hn; rw [ite_eq_right hn] at hj; exact hj rfl)

theorem weight_mono (U : J → Submodule ℂ C) (P Q : I → V)
    (h : 0 < weight U P Q) (Z : I → V) : weight U Z P ≤ weight U Z Q := by
  apply Finset.sum_le_sum
  intro j _
  by_cases ht : Probe Z P (U ∘ j)
  · rw [ite_eq_left ht, ite_eq_left (probe_post ht (weight_reaches U h))]
  · rw [ite_eq_right ht]
    exact Nat.zero_le _

theorem invariant_totals {X Y : I → V} (hx : ∀ i, X i ≠ 0) (hy : ∀ i, Y i ≠ 0)
    (U : J → Submodule ℂ C) (e : V ⊗[ℂ] C ≃ₗ[ℂ] V ⊗[ℂ] C)
    (σ : Equiv.Perm (I × J))
    (he : ∀ p, ((U p.2).map (TensorProduct.mk ℂ V C (X p.1))).map e.toLinearMap =
      (U (σ p).2).map (TensorProduct.mk ℂ V C (Y (σ p).1))) (Z : I → V) :
    ∑ a : I → I, weight U Z (X ∘ a) = ∑ b : I → I, weight U Z (Y ∘ b) := by
  let t := Equiv.arrowProdEquivProdArrow I (fun _ ↦ I) (fun _ ↦ J)
  let perm := t.symm.trans (((Equiv.refl I).arrowCongr σ).trans t)
  unfold weight
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv perm _ _ fun p ↦ ?_
  have h := probe_transfer (Z := Z) (P := X ∘ p.1) (Q := Y ∘ (perm p).1)
    (U := U ∘ p.2) (W := U ∘ (perm p).2) (fun i ↦ hx _) (fun i ↦ hy _) e
    (fun i ↦ he (p.1 i, p.2 i))
  exact if_congr h rfl rfl

end ATG.Cancellation
