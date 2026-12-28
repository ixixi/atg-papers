module

public import Mathlib.LinearAlgebra.Matrix.Rank

/-! Common matrix-valued tests for sums of local images of diagonal-label tensors. -/

@[expose] public section

namespace ATG.Projective
open Matrix
noncomputable section

variable {K X Y U W I : Type*} [Field K]
variable [Fintype X] [Fintype Y] [Fintype U] [Fintype W] [Fintype I]

omit [Fintype U] in
theorem rank_add_bound (A B : Matrix U W K) : (A + B).rank ≤ A.rank + B.rank := by
  rw [← finrank_range_mulVecLin, ← finrank_range_mulVecLin, ← finrank_range_mulVecLin,
    Matrix.mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le A.mulVecLin B.mulVecLin)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

omit [Fintype U] in
theorem rank_sum_bound (A : I → Matrix U W K) :
    (∑ i, A i).rank ≤ ∑ i, (A i).rank := by
  classical
  suffices ∀ s : Finset I, (∑ i ∈ s, A i).rank ≤ ∑ i ∈ s, (A i).rank from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (rank_add_bound ..).trans (Nat.add_le_add_left ih _)

omit [Fintype U] in
theorem rank_blocks [DecidableEq X] (M : X → Matrix U W K) :
    (blockDiagonal M).rank = ∑ x, (M x).rank := by
  have h (v : W × X → K) (x : X) :
      (fun u => (blockDiagonal M).mulVecLin v (u,x)) =
        (M x).mulVecLin (fun w => v (w,x)) := by
    funext u
    simp [mulVec_apply, dotProduct, Fintype.sum_prod_type,
      blockDiagonal_apply, ite_mul]
  let f : (blockDiagonal M).mulVecLin.range →ₗ[K] (∀ x, (M x).mulVecLin.range) :=
    { toFun := fun y x => ⟨fun u => y.val (u,x), by
        obtain ⟨v,hv⟩ := y.property
        rw [← hv, h]
        exact LinearMap.mem_range_self _ _⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hf : Function.Bijective f := by
    constructor
    · intro y z hEq
      apply Subtype.ext
      funext ⟨u,x⟩
      exact congrFun (congrArg Subtype.val (congrFun hEq x)) u
    · intro z
      choose v hv using fun x => (z x).property
      let w : W × X → K := fun p => v p.2 p.1
      refine ⟨⟨_, LinearMap.mem_range_self _ w⟩, ?_⟩
      funext x
      apply Subtype.ext
      exact (h w x).trans (hv x)
  simpa only [Module.finrank_pi_fintype, finrank_range_mulVecLin] using
    (LinearEquiv.ofBijective f hf).finrank_eq

variable {V : Type*} [AddCommGroup V] [Module K V]

/-- A local image with arbitrary label maps. The vectors already include the
    chosen map on the third leg. -/
def image (v : X → V) (A B : Matrix Y X K) : Matrix Y Y V :=
  of fun a b => ∑ x, (A a x * B b x) • v x

/-- Apply the same linear matrix test to each coefficient of a tensor. -/
def probe (M : V →ₗ[K] Matrix U W K) :
    Matrix Y Y V →ₗ[K] Matrix (U × Y) (W × Y) K where
  toFun T := of fun a b => M (T a.2 b.2) a.1 b.1
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

omit [Fintype Y] [Fintype U] [Fintype W] in
theorem probe_diagonal [DecidableEq Y] (M : V →ₗ[K] Matrix U W K) (y : Y → V) :
    probe M (diagonal y) = blockDiagonal (fun b => M (y b)) := by
  ext ⟨u,a⟩ ⟨w,b⟩
  by_cases h : a = b <;> simp [probe, diagonal_apply, blockDiagonal_apply, h]

/-- Acting on the label while leaving the test index untouched. -/
def liftLabel (U : Type*) [DecidableEq U] (A : Matrix Y X K) : Matrix (U × Y) (U × X) K :=
  of fun a b => if a.1 = b.1 then A a.2 b.2 else 0

omit [Fintype Y] in
theorem probe_image [DecidableEq X] [DecidableEq U] [DecidableEq W]
    (M : V →ₗ[K] Matrix U W K) (v : X → V) (A B : Matrix Y X K) :
    probe M (image v A B) =
      liftLabel U A * blockDiagonal (fun x => M (v x)) * (liftLabel W B)ᵀ := by
  ext ⟨u,a⟩ ⟨w,b⟩
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  simp [probe, image, liftLabel, blockDiagonal_apply, Fintype.sum_prod_type,
    ite_mul, mul_ite]
  apply Finset.sum_congr rfl
  intro x _
  ac_rfl

theorem rank_probe_image (M : V →ₗ[K] Matrix U W K) (v : X → V) (A B : Matrix Y X K) :
    (probe M (image v A B)).rank ≤ ∑ x, (M (v x)).rank := by
  classical
  rw [probe_image, ← rank_blocks]
  exact (rank_mul_le_left ..).trans (rank_mul_le_right ..)

/-- A common rank test, allowing an arbitrary residual tensor. -/
theorem test_bound [DecidableEq Y] (M : V →ₗ[K] Matrix U W K)
    (v : I → X → V) (y : Y → V) (A B : I → Matrix Y X K) :
    ∑ b, (M (y b)).rank ≤ (∑ i, ∑ x, (M (v i x)).rank) +
      (probe M (diagonal y - ∑ i, image (v i) (A i) (B i))).rank := by
  let S := ∑ i, image (v i) (A i) (B i)
  calc
    _ = (probe M (diagonal y)).rank := by rw [probe_diagonal, rank_blocks]
    _ = (probe M S + probe M (diagonal y - S)).rank := by rw [← map_add, add_sub_cancel]
    _ ≤ _ := by
      apply (rank_add_bound ..).trans
      apply Nat.add_le_add_right
      unfold S
      rw [map_sum]
      exact (rank_sum_bound _).trans (Finset.sum_le_sum fun i _ => rank_probe_image ..)

theorem exact_test_bound [DecidableEq Y] (M : V →ₗ[K] Matrix U W K)
    (v : I → X → V) (y : Y → V) (A B : I → Matrix Y X K)
    (h : diagonal y = ∑ i, image (v i) (A i) (B i)) :
    ∑ b, (M (y b)).rank ≤ ∑ i, ∑ x, (M (v i x)).rank := by
  simpa only [h, sub_self, map_zero, rank_zero, add_zero] using test_bound M v y A B

section Scalar
variable {C : Type*} [Fintype C]

def scalar (z : C → K) : (C → K) →ₗ[K] Matrix Unit Unit K where
  toFun v := of fun _ _ => ∑ k, z k * v k
  map_add' _ _ := by ext; simp [mul_add, Finset.sum_add_distrib]
  map_smul' _ _ := by ext; simp [Finset.mul_sum, mul_left_comm]

/-- Counts a surviving label. -/
def survives (z v : C → K) : ℕ :=
  open Classical in if (∑ k, z k * v k) = 0 then 0 else 1

theorem rank_scalar (z v : C → K) : (scalar z v).rank = survives z v := by
  classical
  have h : scalar z v = (∑ k, z k * v k) • (1 : Matrix Unit Unit K) := by
    ext a b
    simp [scalar]
  rw [h]
  unfold survives
  split
  · rename_i h0
    rw [h0, zero_smul, rank_zero]
  · rename_i h0
    rw [rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero h0), rank_one]
    simp

def rowTest : (C → K) →ₗ[K] Matrix Unit C K where
  toFun v := of fun _ k => v k
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def colTest : (C → K) →ₗ[K] Matrix C Unit K where
  toFun v := of fun k _ => v k
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Smaller of the two label flattening ranks. -/
def cutRank (R : Matrix Y Y (C → K)) : ℕ :=
  min (probe rowTest R).rank (probe colTest R).rank

theorem rank_contract_le [DecidableEq Y] (z : C → K) (R : Matrix Y Y (C → K)) :
    (probe (scalar z) R).rank ≤ cutRank R := by
  let Z : Matrix (C × Y) (Unit × Y) K := blockDiagonal fun _ => of fun k _ => z k
  have ha : probe (scalar z) R = probe rowTest R * Z := by
    ext ⟨_,a⟩ ⟨_,b⟩
    simp only [Matrix.mul_apply]
    simp [Z, blockDiagonal_apply, probe, rowTest, scalar, Fintype.sum_prod_type,
      mul_comm]
    rfl
  have hb : probe (scalar z) R = Zᵀ * probe colTest R := by
    ext ⟨_,a⟩ ⟨_,b⟩
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    simp [Z, blockDiagonal_apply, probe, colTest, scalar, Fintype.sum_prod_type, ite_mul]
    rfl
  exact le_min ((congrArg Matrix.rank ha).trans_le (rank_mul_le_left ..))
    ((congrArg Matrix.rank hb).trans_le (rank_mul_le_right ..))

theorem count_bound [DecidableEq Y] (z : C → K)
    (v : I → X → C → K) (y : Y → C → K) (A B : I → Matrix Y X K) :
    ∑ b, survives z (y b) ≤ (∑ i, ∑ x, survives z (v i x)) +
      cutRank (diagonal y - ∑ i, image (v i) (A i) (B i)) := by
  have h := test_bound (scalar z) v y A B
  simp only [rank_scalar] at h
  exact h.trans (Nat.add_le_add_left (rank_contract_le ..) _)

omit [Fintype Y] [Fintype C] in
@[simp] theorem cutRank_zero : cutRank (0 : Matrix Y Y (C → K)) = 0 := by
  simp [cutRank]

end Scalar

end
end ATG.Projective
