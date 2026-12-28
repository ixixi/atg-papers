module

public import ATG.E.Threshold
public import ATG.E.FourWords

/-! Shared labels as a separated catalyst, and the sharp length threshold. -/

@[expose] public section

namespace ATG.Projective
open Finset Matrix
noncomputable section

variable {K : Type*} [Field K] {x y : Fin 4 → Plane K} {n q : ℕ}

def shared (q : ℕ) : K →ₗ[K] Matrix (Fin q) (Fin q) K where
  toFun a := a • 1
  map_add' _ _ := add_smul ..
  map_smul' _ _ := mul_smul ..

theorem shared_nonzero (hq : 0 < q) : (shared q : K →ₗ[K] Matrix (Fin q) (Fin q) K) ≠ 0 := by
  let i : Fin q := ⟨0,hq⟩
  intro h
  have hh := congrFun (congrFun (LinearMap.congr_fun h 1) i) i
  simp [shared] at hh

variable {X C : Type} [DecidableEq X] [Fintype X] [Fintype C]

def applyScalar (z : C → K) (a : K) : Matrix X X (C → K) →ₗ[K] Matrix X X K where
  toFun E := of fun i j => (∑ k, z k * E i j k) * a
  map_add' E F := by ext; simp [mul_add, sum_add_distrib, add_mul]
  map_smul' r E := by
    ext i j
    simp [mul_left_comm]
    rw [← Finset.mul_sum, mul_assoc]

omit [Fintype X] in
theorem shared_slice (v : X → C → K) (z : C → K) (a : K) :
    applyScalar z a (diagonal (fun i : Fin q × X => v i.2)) =
      slice z (shared q a) v := by
  ext ⟨h,i⟩ ⟨k,j⟩
  by_cases hij : i = j <;> by_cases hhk : h = k <;>
    simp [applyScalar, diagonal_apply, slice, shared, blockDiagonal_apply, hij, hhk]

theorem shared_image (v : X → C → K) (z : C → K) (a : K)
    (A B : Matrix (Fin q × X) (Fin q × X) K) :
    applyScalar z a (image (fun i : Fin q × X => v i.2) A B) =
      A * slice z (shared q a) v * Bᵀ := by
  rw [← shared_slice]
  ext b c
  simp only [applyScalar, image, LinearMap.coe_mk, AddHom.coe_mk, of_apply,
    Matrix.mul_apply, transpose_apply, diagonal_apply, ite_apply]
  simp [mul_ite, ite_mul, Finset.sum_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  ring

theorem shared_return (v : Bool → X → C → K) (w : X → C → K)
    (A B : Bool → Matrix (Fin q × X) (Fin q × X) K)
    (he : diagonal (fun i : Fin q × X => w i.2) =
      ∑ j, image (fun i : Fin q × X => v j i.2) (A j) (B j)) :
    Returns v w (shared q) (fun _ => LinearMap.id) A B := by
  intro z a
  unfold sliceError
  apply sub_eq_zero.mpr
  have hh := congrArg (applyScalar z a) he
  rw [shared_slice, map_sum] at hh
  simpa only [shared_image, LinearMap.id_apply] using hh

theorem four_return (hx : Configuration x) (hy : Configuration y) (hne : ¬ Equivalent x y) :
    (shared 8 : K →ₗ[K] Matrix (Fin 8) (Fin 8) K) ≠ 0 ∧
    ∃ A B : Bool → Matrix (Label 8 4 4) (Label 8 4 4) K,
      Returns (fun i => grid (fun _ : Fin 4 => align hx hy i ∘ x))
        (grid (fun _ : Fin 4 => y)) (shared 8) (fun _ => LinearMap.id) A B := by
  obtain ⟨A,B,h⟩ := four_exact hx hy hne
  exact ⟨shared_nonzero (by decide), A, B, shared_return _ _ _ _ h⟩

theorem copies_strict (hx : Configuration x) (hy : Configuration y) (hne : ¬ Equivalent x y)
    (hn : 0 < n) (hq : 0 < q) (g : Fin n → Plane K →ₗ[K] Plane K) :
    ∃ z : Fin n → Plane K,
      (∑ w, survives (tensor z) (copies q (fun j => g j ∘ x) w)) <
      ∑ w, survives (tensor z) (copies q (fun _ => y) w) := by
  obtain ⟨z,hz⟩ := one_strict hx hy hne hn g
  refine ⟨z, ?_⟩
  rw [count_grid, count_grid] at hz
  rw [count_copies, count_copies]
  exact Nat.mul_lt_mul_of_pos_left hz hq

theorem one_copies_impossible (hx : Configuration x) (hy : Configuration y) (hne : ¬ Equivalent x y)
    (hn : 0 < n) (hq : 0 < q) (g : Fin n → Plane K →ₗ[K] Plane K)
    (A B : Matrix (Label q n 4) (Label q n 4) K) :
    diagonal (copies q (fun _ : Fin n => y)) ≠ image (copies q (fun j => g j ∘ x)) A B := by
  intro he
  obtain ⟨z,hz⟩ := copies_strict hx hy hne hn hq g
  have h := exact_test_bound (scalar (tensor z)) (fun _ : Unit => copies q (fun j => g j ∘ x))
    (copies q (fun _ => y)) (fun _ => A) (fun _ => B) (by simpa using he)
  simp only [rank_scalar,Fintype.sum_unique] at h
  exact hz.not_ge h

theorem one_no_return {U W Ω : Type*} [Fintype U] [Fintype W] [AddCommGroup Ω] [Module K Ω]
    {R : Ω →ₗ[K] Matrix U W K}
    (hx : Configuration x) (hy : Configuration y) (hne : ¬ Equivalent x y)
    (hn : 0 < n) (hq : 0 < q) (g : Fin n → Plane K →ₗ[K] Plane K)
    (hR : R ≠ 0) (H : Unit → Ω →ₗ[K] Ω)
    (A : Unit → Matrix (U × Label q n 4) (U × Label q n 4) K)
    (B : Unit → Matrix (W × Label q n 4) (W × Label q n 4) K) :
    ¬ Returns (fun _ => copies q (fun j => g j ∘ x)) (copies q (fun _ => y)) R H A B := by
  intro he
  obtain ⟨z,hz⟩ := copies_strict hx hy hne hn hq g
  exact hz.not_ge (by simpa only [Fintype.sum_unique] using cancel_slice _ _ hR H A B he (tensor z))

def AdmitsTwo (x y : Fin 4 → Plane K) (n : ℕ) : Prop :=
  ∃ q : ℕ, 0 < q ∧ ∃ (g : Bool → Fin n → Plane K →ₗ[K] Plane K)
      (A B : Bool → Matrix (Label q n 4) (Label q n 4) K),
    diagonal (copies q (fun _ : Fin n => y)) =
      ∑ i, image (copies q (linearGrid x g i)) (A i) (B i)

theorem four_maximum (hx : Configuration x) (hy : Configuration y) (hne : ¬ Equivalent x y) :
    IsGreatest {n | AdmitsTwo x y n} 4 := by
  constructor
  · obtain ⟨A,B,h⟩ := four_exact hx hy hne
    exact ⟨8, by decide, fun i _ => (align hx hy i).toLinearMap, A, B, h⟩
  · rintro n ⟨q,hq,g,A,B,h⟩
    exact le_of_not_gt fun hn => five_linear_impossible hx hy hne hn hq g A B h

theorem table_traces :
    (∀ a : Letter, start (a,0,0) = ![2,2,1,1,1,1] a ∧
      firstTable (a,0,0) = ![2,2,2,1,0,0] a) ∧
    (∀ b : Letter, firstTable (0,b,0) = ![2,2,0,0,1,1] b ∧
      secondTable (0,b,0) = ![2,2,0,1,0,0] b) ∧
    (∀ c : Letter, secondTable (0,0,c) = ![2,2,0,0,0,1] c ∧
      finish (0,0,c) = ![1,1,1,1,0,0] c) := by decide +kernel

end
end ATG.Projective
