module

public import ATG.Cancellation.DegLimit

/-! Columnwise limits lift to single local images. -/

@[expose] public section
noncomputable section
namespace ATG.Cancellation

open Module Filter
open scoped Topology

variable {I V : Type} [Fintype I] [AddCommGroup V] [Module ℂ V]

/-- One rescaled record column, in position i. -/
def columnMap (i : I) : V →ₗ[ℂ] (I → ℂ) →ₗ[ℂ] (I → ℂ) →ₗ[ℂ] V where
  toFun v := LinearMap.mk₂ ℂ (fun a b => (a i * b i) • v)
    (by intros; simp [add_mul,add_smul]) (by intros; simp [mul_assoc,smul_smul])
    (by intros; simp [mul_add,add_smul]) (by intros; simp [mul_left_comm,smul_smul])
  map_add' := by intros; ext; simp [smul_add]
  map_smul' := by intros; ext; simp [smul_smul,mul_comm]

theorem columnMap_sum (σ : Equiv.Perm I) (Y : I → V) :
    (∑ i, columnMap (σ i) (Y (σ i))) = labelled Y := by
  rw [Equiv.sum_comp σ (fun i => columnMap i (Y i))]
  ext a b
  simp [LinearMap.sum_apply,columnMap,labelled,labelledOver]

/-- Multipliers and linear maps may be singular. All columns use the same sequence. -/
theorem degenerates_of_scaled {X Y : I → V} (σ : Equiv.Perm I)
    (f : ℕ → End ℂ V) (c : ℕ → I → ℂ)
    (h : ∀ i, ∀ l : Dual ℂ V, Tendsto (fun n => l (c n i • f n (X i))) atTop (𝓝 (l (Y (σ i))))) :
    Degenerates (labelled X) (labelled Y) := by
  let g : ℕ → Changes (I → ℂ) (I → ℂ) V := fun n =>
    (LinearMap.pi (fun i => c n i • LinearMap.proj (σ i)),
     LinearMap.pi (fun i => LinearMap.proj (σ i)),f n)
  have he (n : ℕ) : imageBy (labelled X) (g n) =
      ∑ i, columnMap (σ i) (c n i • f n (X i)) := by
    ext a b
    simp [imageBy_apply,g,LinearMap.sum_apply,labelled,labelledOver,columnMap,map_sum,smul_smul,
      mul_comm,mul_left_comm]
  refine ⟨g,fun l => ?_⟩
  simp_rw [he,← columnMap_sum σ Y,map_sum]
  exact tendsto_finsetSum _ (fun i _ => h i (l.comp (columnMap (σ i))))

end ATG.Cancellation
