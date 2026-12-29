module

public import ATG.Cancellation.DegLimit
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-! Ranks of lists and maps under simultaneous convergence against all linear forms. -/

@[expose] public section
noncomputable section
namespace ATG.Cancellation

open Module Filter
open scoped Topology

variable {I E V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

theorem finrank_span_limit_le (g : ℕ → I → V) (f : I → V)
    (h : ∀ x (l : Dual ℂ V), Tendsto (fun n => l (g n x)) atTop (𝓝 (l (f x))))
    (d : ℕ) (hd : ∀ n, finrank ℂ (Submodule.span ℂ (Set.range (g n))) ≤ d) :
    finrank ℂ (Submodule.span ℂ (Set.range f)) ≤ d := by
  classical
  let e := (Module.finBasis ℂ V).equivFun
  obtain ⟨κ,a,_,ha,hI⟩ := exists_linearIndependent' ℂ f
  have : Finite κ := hI.finite
  let := Fintype.ofFinite κ
  have h' : Tendsto (fun n i => e (g n (a i))) atTop (𝓝 (fun i => e (f (a i)))) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j =>
      h (a i) ((LinearMap.proj j).comp e.toLinearMap)
  obtain ⟨n,hn⟩ := (h'.eventually (hI.map' e.toLinearMap e.ker).eventually).exists
  have hi : LinearIndependent ℂ (g n ∘ a) := LinearIndependent.of_comp e.toLinearMap hn
  rw [← ha, finrank_span_eq_card hI, ← finrank_span_eq_card hi]
  exact le_trans (Submodule.finrank_mono (Submodule.span_mono (Set.range_comp_subset_range _ _)))
    (hd n)

theorem finrank_range_limit_le [AddCommGroup E] [Module ℂ E]
    (g : ℕ → E →ₗ[ℂ] V) (f : E →ₗ[ℂ] V)
    (h : ∀ x (l : Dual ℂ V), Tendsto (fun n => l (g n x)) atTop (𝓝 (l (f x))))
    (d : ℕ) (hd : ∀ n, finrank ℂ (LinearMap.range (g n)) ≤ d) :
    finrank ℂ (LinearMap.range f) ≤ d := by
  have he (u : E →ₗ[ℂ] V) : Submodule.span ℂ (Set.range u) = LinearMap.range u :=
    by rw [← LinearMap.coe_range, Submodule.span_eq]
  rw [← he]
  apply finrank_span_limit_le (fun n => g n) f h d
  intro n
  rw [he]
  exact hd n

theorem rank_le_of_scaled {X Y : I → V} (σ : Equiv.Perm I) (f : ℕ → End ℂ V) (c : ℕ → I → ℂ)
    (h : ∀ i, ∀ l : Dual ℂ V, Tendsto (fun n => l (c n i • f n (X i))) atTop (𝓝 (l (Y (σ i)))))
    (s : Set I) :
    finrank ℂ (Submodule.span ℂ (Set.range (fun i : s => Y (σ i)))) ≤
      finrank ℂ (Submodule.span ℂ (Set.range (fun i : s => X i))) := by
  refine finrank_span_limit_le (fun n (i : s) => c n i • f n (X i)) _ (fun i => h i) _ ?_
  intro n
  refine le_trans (Submodule.finrank_mono ?_) (Submodule.finrank_map_le (f n) _)
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact Submodule.smul_mem _ _ ⟨X i,Submodule.subset_span ⟨i,rfl⟩,rfl⟩

end ATG.Cancellation
