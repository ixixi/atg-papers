module

public import ATG.Cancellation.MultiBasis
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! The profile order and recovery without assuming either span is full. -/

@[expose] public section
noncomputable section
namespace ATG.Cancellation

open Module Submodule TensorProduct
open scoped Classical

variable {𝕜 : Type} [Field 𝕜]
variable {I J V C : Type} [AddCommGroup V] [Module 𝕜 V]
  [AddCommGroup C] [Module 𝕜 C] {P Q X Y : I → V}

theorem Reaches.precomp (h : Reaches 𝕜 P Q) (r : I → I) :
    Reaches 𝕜 (P ∘ r) (Q ∘ r) := by
  intro i
  obtain ⟨f,c,hc,he⟩ := h (r i)
  exact ⟨f,c ∘ r,hc,fun j => he (r j)⟩

theorem Reaches.of_equiv (e : V ≃ₗ[𝕜] V) (he : ∀ i, ∃ c : 𝕜, c ≠ 0 ∧ e (P i) = c • Q i) :
    Reaches 𝕜 P Q := by
  choose c hc h using he
  exact fun i => ⟨e.toLinearMap,c,hc i,h⟩

variable [Fintype I] [Fintype J] [Nonempty J]

theorem weight_pos_iff (U : J → Submodule 𝕜 C) (hu : ∀ j, U j ≠ ⊥) (P Q : I → V) :
    0 < weight U P Q ↔ Reaches 𝕜 P Q := by
  refine ⟨weight_reaches U, fun h => ?_⟩
  exact (weight_self U hu P).trans_le (Finset.sum_le_sum fun j _ => by
    by_cases ht : Probe P P (U ∘ j)
    · rw [ite_eq_left ht,ite_eq_left (probe_post ht h)]
    · rw [ite_eq_right ht]
      exact Nat.zero_le _)

theorem profile_le_iff (U : J → Submodule 𝕜 C) (hu : ∀ j, U j ≠ ⊥) (P Q : I → V) :
    (∀ Z, weight U Z P ≤ weight U Z Q) ↔ Reaches 𝕜 P Q :=
  ⟨fun h => weight_reaches U ((weight_self U hu P).trans_le (h P)),
    fun h => weight_mono U P Q ((weight_pos_iff U hu P Q).mpr h)⟩

theorem profile_eq_iff [FiniteDimensional 𝕜 V] (U : J → Submodule 𝕜 C) (hu : ∀ j, U j ≠ ⊥) (P Q : I → V) :
    (∀ Z, weight U Z P = weight U Z Q) ↔
      ∃ e : V ≃ₗ[𝕜] V, ∀ i, ∃ c : 𝕜, c ≠ 0 ∧ e (P i) = c • Q i := by
  constructor
  · intro h
    exact ((profile_le_iff U hu P Q).mp (fun Z => (h Z).le)).extend
      ((profile_le_iff U hu Q P).mp fun Z => (h Z).ge)
  · rintro ⟨e,he⟩ Z
    refine le_antisymm ((profile_le_iff U hu _ _).mpr (Reaches.of_equiv e he) Z)
      ((profile_le_iff U hu _ _).mpr (Reaches.of_equiv e.symm fun i => ?_) Z)
    obtain ⟨c,hc,hi⟩ := he i
    exact ⟨c⁻¹,inv_ne_zero hc,e.symm_apply_eq.mpr (by rw [map_smul,hi,inv_smul_smul₀ hc])⟩

end ATG.Cancellation
