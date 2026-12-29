module

public import ATG.Cancellation.DegStabilizer

/-! Explicit forms of the component criterion and the residual kernel. -/

@[expose] public section
noncomputable section
namespace ATG.Cancellation

open Module
open scoped TensorProduct

variable {I V A B C : Type}
  [AddCommGroup V] [Module ℂ V] [AddCommGroup A] [Module ℂ A]
  [AddCommGroup B] [Module ℂ B] [AddCommGroup C] [Module ℂ C]

theorem mem_lineAlgebra_iff [Fintype I] (X : I → V) (a : I → ℂ) :
    a ∈ lineAlgebra X ↔ ∀ i j, columnClass X i = columnClass X j → a i = a j := by
  classical
  refine ⟨fun h i j hij => columnClass_eq.mp hij _ h, ?_⟩
  intro h
  have ha : a = ∑ q : ColumnClass X, a q.out •
      (fun i => if columnClass X i = q then (1 : ℂ) else 0) := by
    funext i
    simpa [Finset.sum_apply] using (h _ i (columnClass_out X (columnClass X i))).symm
  rw [ha]
  exact (lineAlgebra X).sum_mem fun q _ =>
    (lineAlgebra X).smul_mem _ (lineAlgebra_indicator X q)

theorem mem_effects_iff (R F : A →ₗ[ℂ] B →ₗ[ℂ] C) :
    F ∈ effects R ↔ ∃ (P : End ℂ A) (Q : End ℂ B) (H : End ℂ C),
      (∀ a b, F a b = R (P a) b + R a (Q b)) ∧ (∀ a b, F a b = H (R a b)) := by
  constructor
  · rintro ⟨g,hg,rfl⟩
    refine ⟨g.1,g.2.1,-g.2.2,fun _ _ => rfl,fun a b => ?_⟩
    exact eq_neg_of_add_eq_zero_left
      (LinearMap.congr_fun (LinearMap.congr_fun (LinearMap.mem_ker.mp hg) a) b)
  · rintro ⟨P,Q,H,h1,h2⟩
    refine ⟨(P,Q,-H), LinearMap.mem_ker.mpr ?_, ?_⟩
    · ext a b
      change R (P a) b + R a (Q b) + -H (R a b) = 0
      rw [← h1, h2, add_neg_cancel]
    · ext a b
      exact (h1 a b).symm

namespace Stab
variable [Fintype I] (X : I → V) (R : A →ₗ[ℂ] B →ₗ[ℂ] C)

theorem mem_residual_iff [DecidableEq I] (hx : Simple X)
    (hspan : Submodule.span ℂ (Set.range X) = ⊤)
    (g : Changes (I → A) (I → B) (V ⊗[ℂ] C)) :
    g ∈ LinearMap.range (residual X R hx) ↔
    (∀ i j : I, i ≠ j → ∀ a b, R (g.1 (Pi.single i a) j) b = 0 ∧
      R a (g.2.1 (Pi.single j b) i) = 0) ∧
    (∀ i, diag R i g = 0) ∧ (∀ v a b, g.2.2 (v ⊗ₜ[ℂ] R a b) = 0) := by
  constructor
  · rintro ⟨⟨⟨f,hf⟩,hr⟩,rfl⟩
    have hz := kernel_diag_zero X R hx hf (LinearMap.mem_ker.mp hr)
    exact ⟨off_diagonal X R hx hf,hz,kernel_output_zero X R hspan hf hz⟩
  · rintro ⟨hoff,hz,hout⟩
    have hg : g ∈ LinearMap.ker (tangent (mixed X R)) := by
      rw [LinearMap.mem_ker]
      apply LinearMap.pi_ext
      intro i a
      apply LinearMap.pi_ext
      intro j b
      rw [tangent_apply, mixed_single_right, mixed_single_left, mixed_single_right,
        hout, add_zero, LinearMap.zero_apply, LinearMap.zero_apply]
      by_cases hij : i = j
      · subst j
        rw [← TensorProduct.tmul_add, ← diag_apply R i g a b, hz]
        simp
      · obtain ⟨h1,h2⟩ := hoff i j hij a b
        simp [h1,h2]
    refine ⟨⟨⟨g,hg⟩,LinearMap.mem_ker.mpr ?_⟩,rfl⟩
    funext q
    exact Subtype.ext (hz q.out)

variable [FiniteDimensional ℂ A] [FiniteDimensional ℂ B]
  [FiniteDimensional ℂ C] [FiniteDimensional ℂ V]

/-- A single residual dimension works for all simple spanning configurations. -/
theorem uniform_dimension (I V : Type) [Fintype I] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (R : A →ₗ[ℂ] B →ₗ[ℂ] C) :
    ∃ m : ℕ, ∀ X : I → V, Simple X → Submodule.span ℂ (Set.range X) = ⊤ →
      finrank ℂ (LinearMap.ker (tangent (mixed X R))) =
        m + finrank ℂ (effects R) * finrank ℂ (lineAlgebra X) := by
  classical
  by_cases h : ∃ X : I → V, Simple X ∧ Submodule.span ℂ (Set.range X) = ⊤
  · obtain ⟨X,hx,hsx⟩ := h
    refine ⟨finrank ℂ (LinearMap.range (residual X R hx)), ?_⟩
    intro Y hy hsy
    have he := le_antisymm (residual_le Y R hy hsy hx) (residual_le X R hx hsx hy)
    rw [dimension Y R hy, he, Nat.add_comm, Nat.mul_comm]
  · exact ⟨0,fun X hx hsx => (h ⟨X,hx,hsx⟩).elim⟩

end Stab
end ATG.Cancellation
