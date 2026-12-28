module

public import ATG.D.RankTest

/-! Maximum-rank slices for catalysts with a separate third leg. -/

@[expose] public section

namespace ATG.Projective
open Matrix
noncomputable section

variable {K C U W Ω I X Y : Type*} [Field K] [AddCommGroup Ω] [Module K Ω]
variable [Fintype W]

theorem positive_rank {M : Matrix U W K} (h : M ≠ 0) : 0 < M.rank := by
  obtain ⟨i,j,hij⟩ : ∃ i j, M i j ≠ 0 := by
    by_contra! hz
    exact h (Matrix.ext hz)
  have he : M.submatrix (fun _ : Unit => i) (fun _ : Unit => j) =
      M i j • (1 : Matrix Unit Unit K) := by
    ext a b
    simp
  have hb := M.rank_submatrix_le (fun _ : Unit => i) (fun _ : Unit => j)
  rw [he, rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hij), rank_one] at hb
  exact lt_of_lt_of_le (by decide) hb

/-- Even if every slice is singular, a nonzero tensor has a positive maximum slice rank. -/
theorem max_slice {R : Ω →ₗ[K] Matrix U W K} (hR : R ≠ 0) :
    ∃ ω, 0 < (R ω).rank ∧ ∀ η, (R η).rank ≤ (R ω).rank := by
  classical
  obtain ⟨η,hη⟩ : ∃ η, R η ≠ 0 := by
    by_contra! hz
    exact hR (LinearMap.ext hz)
  let P := fun n => ∃ ω, (R ω).rank = n
  have hm (a : Ω) : (R a).rank ≤ Nat.findGreatest P (Fintype.card W) :=
    Nat.le_findGreatest (rank_le_card_width _) ⟨a,rfl⟩
  obtain ⟨ω,hω⟩ := Nat.findGreatest_spec (P := P) (rank_le_card_width (R η)) ⟨η,rfl⟩
  exact ⟨ω, hω.symm ▸ (positive_rank hη).trans_le (hm η), fun a => (hm a).trans_eq hω.symm⟩

variable [Fintype C] [Fintype X] [Fintype Y] [Fintype U] [Fintype I]
variable [DecidableEq X] [DecidableEq Y]

/-- Evaluate on third-leg covectors z and ω. M is the catalyst slice at ω. -/
def slice (z : C → K) (M : Matrix U W K) (v : X → C → K) : Matrix (U × X) (W × X) K :=
  blockDiagonal fun x => (∑ k, z k * v x k) • M

omit [Fintype U] in
theorem rank_slice (z : C → K) (M : Matrix U W K) (v : X → C → K) :
    (slice z M v).rank = (∑ x, survives z (v x)) * M.rank := by
  rw [slice, rank_blocks, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  unfold survives
  split
  · rename_i h
    rw [h, zero_smul, rank_zero, zero_mul]
  · rename_i h
    rw [rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero h), one_mul]

/-- Error of the transformation at a pair of covectors. The label maps mix input labels
    with arbitrary catalyst coordinates. The maps H act on catalyst covectors only. -/
def sliceError (v : I → X → C → K) (y : Y → C → K)
    (R : Ω →ₗ[K] Matrix U W K) (H : I → Ω →ₗ[K] Ω)
    (A : I → Matrix (U × Y) (U × X) K) (B : I → Matrix (W × Y) (W × X) K)
    (z : C → K) (ω : Ω) :=
  slice z (R ω) y - ∑ i, A i * slice z (R (H i ω)) (v i) * (B i)ᵀ

/-- Tensor equality in the bilinear representation on the two third-leg dual spaces. -/
def Returns (v : I → X → C → K) (y : Y → C → K)
    (R : Ω →ₗ[K] Matrix U W K) (H : I → Ω →ₗ[K] Ω)
    (A : I → Matrix (U × Y) (U × X) K) (B : I → Matrix (W × Y) (W × X) K) : Prop :=
  ∀ z ω, sliceError v y R H A B z ω = 0

theorem slice_bound (v : I → X → C → K) (y : Y → C → K)
    (R : Ω →ₗ[K] Matrix U W K) (H : I → Ω →ₗ[K] Ω)
    (A : I → Matrix (U × Y) (U × X) K) (B : I → Matrix (W × Y) (W × X) K)
    (z : C → K) (ω : Ω) (hmax : ∀ η, (R η).rank ≤ (R ω).rank) :
    (∑ b, survives z (y b)) * (R ω).rank ≤
      (∑ i, ∑ x, survives z (v i x)) * (R ω).rank + (sliceError v y R H A B z ω).rank := by
  let S := ∑ i, A i * slice z (R (H i ω)) (v i) * (B i)ᵀ
  calc
    _ = (slice z (R ω) y).rank := (rank_slice ..).symm
    _ = (S + sliceError v y R H A B z ω).rank := by
      unfold sliceError S
      rw [add_sub_cancel]
    _ ≤ _ := by
      apply (rank_add_bound ..).trans
      apply Nat.add_le_add_right
      rw [Finset.sum_mul]
      apply (rank_sum_bound _).trans
      refine Finset.sum_le_sum fun i _ => ?_
      apply (rank_mul_le_left ..).trans
      apply (rank_mul_le_right ..).trans
      rw [rank_slice]
      exact Nat.mul_le_mul_left _ (hmax _)

theorem cancel_slice (v : I → X → C → K) (y : Y → C → K)
    {R : Ω →ₗ[K] Matrix U W K} (hR : R ≠ 0) (H : I → Ω →ₗ[K] Ω)
    (A : I → Matrix (U × Y) (U × X) K) (B : I → Matrix (W × Y) (W × X) K)
    (he : Returns v y R H A B) (z : C → K) :
    ∑ b, survives z (y b) ≤ ∑ i, ∑ x, survives z (v i x) := by
  obtain ⟨ω,hpos,hmax⟩ := max_slice hR
  have h := slice_bound v y R H A B z ω hmax
  rw [he, rank_zero, add_zero] at h
  exact Nat.le_of_mul_le_mul_right h hpos

end
end ATG.Projective
