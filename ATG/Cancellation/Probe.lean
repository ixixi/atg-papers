module

public import ATG.Cancellation.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi

/-! Linear tests on tuples of tensor-product subspaces. -/

@[expose] public section

noncomputable section

namespace ATG.Cancellation

open TensorProduct
open scoped Classical

variable {𝕜 : Type} [Field 𝕜]
variable {I J V C : Type} [AddCommGroup V] [Module 𝕜 V] [AddCommGroup C] [Module 𝕜 C]

/-- For each specified index one linear map realizes all incidences and
does not vanish there. This test works over finite fields as well. -/
def Reaches (𝕜 : Type) [Field 𝕜] [Module 𝕜 V] (P Q : I → V) : Prop :=
  ∀ i, ∃ (f : V →ₗ[𝕜] V) (c : I → 𝕜), c i ≠ 0 ∧ ∀ j, f (P j) = c j • Q j

/-- One tuple of subspaces and a separate witness for each prescribed position. -/
def Probe (Z P : I → V) (U : I → Submodule 𝕜 C) : Prop :=
  ∀ i, ∃ (f : V →ₗ[𝕜] V ⊗[𝕜] C) (u : I → C), u i ≠ 0 ∧
    ∀ j, u j ∈ U j ∧ f (Z j) = P j ⊗ₜ[𝕜] u j

/-- Contraction in the second variable of a tensor product. -/
def contractRight (l : Module.Dual 𝕜 C) : V ⊗[𝕜] C →ₗ[𝕜] V :=
  (TensorProduct.rid 𝕜 V).toLinearMap.comp (TensorProduct.map LinearMap.id l)

@[simp] theorem contractRight_tmul (l : Module.Dual 𝕜 C) (x : V) (u : C) :
    contractRight l (x ⊗ₜ[𝕜] u) = l u • x := by
  simp [contractRight]

theorem pure_ne_zero {x : V} {u : C} (hx : x ≠ 0) (hu : u ≠ 0) :
    x ⊗ₜ[𝕜] u ≠ 0 := by
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one 𝕜 hu
  intro he
  have bad := congrArg (contractRight (V := V) l) he
  rw [contractRight_tmul, hl, one_smul, map_zero] at bad
  exact hx bad

theorem probe_reaches {Z P : I → V} {U : I → Submodule 𝕜 C}
    (h : Probe Z P U) : Reaches 𝕜 Z P := by
  intro i
  obtain ⟨f,u,hu,he⟩ := h i
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one 𝕜 hu
  refine ⟨(contractRight l).comp f, fun j => l (u j), by simp [hl], fun j => ?_⟩
  rw [LinearMap.comp_apply, (he j).2, contractRight_tmul]

theorem probe_post {Z P Q : I → V} {U : I → Submodule 𝕜 C}
    (h : Probe Z P U) (hr : Reaches 𝕜 P Q) : Probe Z Q U := by
  intro i
  obtain ⟨f,u,hu,he⟩ := h i
  obtain ⟨g,c,hc,hg⟩ := hr i
  refine ⟨(TensorProduct.map g LinearMap.id).comp f, fun j => c j • u j, smul_ne_zero hc hu,
    fun j => ⟨(U j).smul_mem _ (he j).1, ?_⟩⟩
  rw [LinearMap.comp_apply, (he j).2, map_tmul, LinearMap.id_apply, hg, smul_tmul]

theorem probe_map {Z P Q : I → V} {U W : I → Submodule 𝕜 C}
    (hp : ∀ i, P i ≠ 0) (e : V ⊗[𝕜] C ≃ₗ[𝕜] V ⊗[𝕜] C)
    (he : ∀ i, ((U i).map (TensorProduct.mk 𝕜 V C (P i))).map e.toLinearMap =
      (W i).map (TensorProduct.mk 𝕜 V C (Q i))) (h : Probe Z P U) : Probe Z Q W := by
  intro i
  obtain ⟨f,u,hu,hf⟩ := h i
  have hm (j : I) : ∃ w ∈ W j, TensorProduct.mk 𝕜 V C (Q j) w = e (f (Z j)) := by
    apply Submodule.mem_map.mp
    rw [← he]
    exact ⟨_, ⟨u j,(hf j).1,(hf j).2.symm⟩, rfl⟩
  choose w hw hw' using hm
  refine ⟨e.toLinearMap.comp f,w,?_,fun j => ⟨hw j,(hw' j).symm⟩⟩
  intro h0
  have eq := hw' i
  rw [h0, map_zero, (hf i).2, eq_comm] at eq
  exact pure_ne_zero (hp i) hu (e.map_eq_zero_iff.mp eq)

/-- Transport a test through a common invertible map of all the blocks. -/
theorem probe_transfer {Z P Q : I → V} {U W : I → Submodule 𝕜 C}
    (hp : ∀ i, P i ≠ 0) (hq : ∀ i, Q i ≠ 0)
    (e : V ⊗[𝕜] C ≃ₗ[𝕜] V ⊗[𝕜] C)
    (he : ∀ i, ((U i).map (TensorProduct.mk 𝕜 V C (P i))).map e.toLinearMap =
      (W i).map (TensorProduct.mk 𝕜 V C (Q i))) :
    Probe Z P U ↔ Probe Z Q W := by
  refine ⟨probe_map hp e he, probe_map hq e.symm (fun i => ?_)⟩
  rw [← he, ← Submodule.map_comp]
  simp

variable [Fintype I] [Fintype J]

/-- Number of choices of second-factor indices that pass a test. -/
def weight (U : J → Submodule 𝕜 C) (Z P : I → V) : ℕ :=
  ∑ j : I → J, if Probe Z P (U ∘ j) then 1 else 0

theorem weight_self [Nonempty J] (U : J → Submodule 𝕜 C) (hu : ∀ j, U j ≠ ⊥)
    (Z : I → V) : 0 < weight U Z Z := by
  let j := Classical.arbitrary J
  obtain ⟨u, hm, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hu j)
  have test : Probe Z Z (U ∘ fun _ ↦ j) :=
    fun _ => ⟨(TensorProduct.mk 𝕜 V C).flip u, fun _ => u, hn, fun _ => ⟨hm, rfl⟩⟩
  exact lt_of_lt_of_le (show 0 < if Probe Z Z (U ∘ fun _ ↦ j) then (1 : ℕ) else 0 by
    rw [ite_eq_left test]; exact Nat.one_pos) (Finset.single_le_sum
      (f := fun j : I → J ↦ if Probe Z Z (U ∘ j) then 1 else 0)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _))

theorem weight_reaches (U : J → Submodule 𝕜 C) {P Q : I → V}
    (h : 0 < weight U P Q) : Reaches 𝕜 P Q := by
  unfold weight at h
  obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h.ne'
  exact probe_reaches (U := U ∘ j) (by by_contra hn; rw [ite_eq_right hn] at hj; exact hj rfl)

theorem weight_mono (U : J → Submodule 𝕜 C) (P Q : I → V)
    (h : 0 < weight U P Q) (Z : I → V) : weight U Z P ≤ weight U Z Q := by
  apply Finset.sum_le_sum
  intro j _
  by_cases ht : Probe Z P (U ∘ j)
  · rw [ite_eq_left ht, ite_eq_left (probe_post ht (weight_reaches U h))]
  · rw [ite_eq_right ht]
    exact Nat.zero_le _

theorem invariant_totals {X Y : I → V} (hx : ∀ i, X i ≠ 0) (hy : ∀ i, Y i ≠ 0)
    (U : J → Submodule 𝕜 C) (e : V ⊗[𝕜] C ≃ₗ[𝕜] V ⊗[𝕜] C)
    (σ : Equiv.Perm (I × J))
    (he : ∀ p, ((U p.2).map (TensorProduct.mk 𝕜 V C (X p.1))).map e.toLinearMap =
      (U (σ p).2).map (TensorProduct.mk 𝕜 V C (Y (σ p).1))) (Z : I → V) :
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
