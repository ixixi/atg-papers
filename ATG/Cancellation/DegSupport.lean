module

public import ATG.Cancellation.GhzRank
public import ATG.Cancellation.Central
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Output support and the source spanning condition for degeneration. -/

@[expose] public section
noncomputable section
namespace ATG.Cancellation

open Module Submodule
open scoped TensorProduct

variable {I V A B C : Type}
  [AddCommGroup V] [Module ℂ V] [AddCommGroup A] [Module ℂ A]
  [AddCommGroup B] [Module ℂ B] [AddCommGroup C] [Module ℂ C]
  {X Y : I → V} {R S : A →ₗ[ℂ] B →ₗ[ℂ] C}

theorem thirdSupport_eq (R : A →ₗ[ℂ] B →ₗ[ℂ] C) :
    thirdSupport R LinearMap.id =
      span ℂ (Set.range (fun u : A × B => R u.1 u.2)) := by
  unfold thirdSupport
  congr 1
  ext z
  exact ⟨fun ⟨a,b,h⟩ => ⟨(a,b),h⟩, fun ⟨u,h⟩ => ⟨u.1,u.2,h⟩⟩

/-- Output rank cannot go up under arbitrary one-term degeneration. -/
theorem Degenerates.output_rank_le [FiniteDimensional ℂ C] (h : Degenerates R S) :
    finrank ℂ (thirdSupport S LinearMap.id) ≤ finrank ℂ (thirdSupport R LinearMap.id) := by
  obtain ⟨g,hg⟩ := h
  rw [thirdSupport_eq S]
  apply finrank_span_limit_le (fun n (u : A × B) => imageBy R (g n) u.1 u.2)
  · intro x l
    exact hg (l.comp ((LinearMap.applyₗ x.2).comp (LinearMap.applyₗ x.1)))
  · intro n
    apply le_trans _ (Submodule.finrank_map_le (g n).2.2 _)
    apply Submodule.finrank_mono
    apply Submodule.span_le.mpr
    rintro _ ⟨u,rfl⟩
    exact ⟨_, third_mem R LinearMap.id ((g n).1 u.1) ((g n).2.1 u.2), rfl⟩

theorem tensor_subtype_injective (U : Submodule ℂ V) (W : Submodule ℂ C) :
    Function.Injective (TensorProduct.map U.subtype W.subtype) := by
  let r := TensorProduct.map U.subtype.leftInverse W.subtype.leftInverse
  have h : r.comp (TensorProduct.map U.subtype W.subtype) = LinearMap.id := by
    apply TensorProduct.ext'
    intro x y
    rw [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply]
    unfold r
    rw [TensorProduct.map_tmul, LinearMap.leftInverse_apply_of_inj U.ker_subtype,
      LinearMap.leftInverse_apply_of_inj W.ker_subtype]
  exact Function.LeftInverse.injective (f := TensorProduct.map U.subtype W.subtype)
    (g := r) (fun x => LinearMap.congr_fun h x)

variable [Fintype I]

theorem mixed_tmul_mem {v : V} {z : C} (hv : v ∈ span ℂ (Set.range X))
    (hz : z ∈ thirdSupport R LinearMap.id) :
    v ⊗ₜ[ℂ] z ∈ thirdSupport (mixed X R) LinearMap.id := by
  classical
  induction hv using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨i,rfl⟩ := h
    induction hz using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨a,b,rfl⟩ := h
      have hh := third_mem (mixed X R) LinearMap.id (Pi.single i a) (Pi.single i b)
      simpa only [LinearMap.id_apply, Stab.mixed_single_right, Pi.single_eq_same] using hh
    | zero => simp
    | add x y _ _ hx hy => rw [TensorProduct.tmul_add]; exact add_mem hx hy
    | smul t x _ hx => rw [TensorProduct.tmul_smul]; exact Submodule.smul_mem _ t hx
  | zero => simp
  | add x y _ _ hx hy => rw [TensorProduct.add_tmul]; exact add_mem hx hy
  | smul t x _ hx => rw [TensorProduct.smul_tmul, TensorProduct.tmul_smul]; exact Submodule.smul_mem _ t hx

theorem mixed_support_eq (X : I → V) (R : A →ₗ[ℂ] B →ₗ[ℂ] C) :
    thirdSupport (mixed X R) LinearMap.id = LinearMap.range (TensorProduct.map
      (span ℂ (Set.range X)).subtype (thirdSupport R LinearMap.id).subtype) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨a,b,rfl⟩
    rw [LinearMap.id_apply, mixed_apply]
    apply Submodule.sum_mem
    intro i _
    let x : span ℂ (Set.range X) := ⟨X i, Submodule.subset_span ⟨i,rfl⟩⟩
    let y : thirdSupport R LinearMap.id := ⟨R (a i) (b i), third_mem R LinearMap.id _ _⟩
    exact ⟨x ⊗ₜ[ℂ] y, TensorProduct.map_tmul _ _ x y⟩
  · rintro _ ⟨z,rfl⟩
    induction z using TensorProduct.inductionOn with
    | tmul x y => rw [TensorProduct.map_tmul]; exact mixed_tmul_mem x.property y.property
    | add x y hx hy => rw [map_add]; exact add_mem hx hy

theorem mixed_output_rank (X : I → V) (R : A →ₗ[ℂ] B →ₗ[ℂ] C) :
    finrank ℂ (thirdSupport (mixed X R) LinearMap.id) =
      finrank ℂ (span ℂ (Set.range X)) * finrank ℂ (thirdSupport R LinearMap.id) := by
  rw [mixed_support_eq, LinearMap.finrank_range_of_inj (tensor_subtype_injective _ _),
    Module.finrank_tensorProduct]

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ C]

theorem Degenerates.column_rank_le (h : Degenerates (mixed X R) (mixed Y R)) (hR : R ≠ 0) :
    finrank ℂ (span ℂ (Set.range Y)) ≤ finrank ℂ (span ℂ (Set.range X)) := by
  have hr := h.output_rank_le
  rw [mixed_output_rank, mixed_output_rank] at hr
  apply Nat.le_of_mul_le_mul_right hr
  rw [Module.finrank_pos_iff, Submodule.nontrivial_iff_ne_bot, third_ne_bot]
  by_contra! hz
  exact hR (LinearMap.ext fun a => LinearMap.ext fun b => hz a b)

theorem Degenerates.source_spans (h : Degenerates (mixed X R) (mixed Y R)) (hR : R ≠ 0)
    (hy : span ℂ (Set.range Y) = ⊤) : span ℂ (Set.range X) = ⊤ := by
  have hr := h.column_rank_le hR
  rw [hy, finrank_top] at hr
  exact Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) hr)

end ATG.Cancellation
