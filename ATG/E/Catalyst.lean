module

public import ATG.E.Contraction
public import ATG.D.Catalyst

/-! Obstructions to exact transformations with a separate catalyst on the third leg. -/

@[expose] public section

namespace ATG.Projective
open Matrix Finset
noncomputable section

variable {K I J U W Ω : Type*} [Field K] [AddCommGroup Ω] [Module K Ω]
variable [Fintype I] [Fintype J] [DecidableEq J] [Fintype U] [Fintype W]
variable {m n q : ℕ} {R : Ω →ₗ[K] Matrix U W K}

/-- A single assignment controls all catalyst slices of maximal rank. -/
theorem assignment_slice (x : I → Fin n → Fin m → Plane K) (y : Fin n → Fin m → Plane K)
    (t : J → Word n m) (H : I → Ω →ₗ[K] Ω)
    (A : I → Matrix (U × J) (U × Label q n m) K)
    (B : I → Matrix (W × J) (W × Label q n m) K)
    (z : Fin n → Plane K) (s : I → Finset (Fin n))
    (hy : ∀ j b, (∑ k, z j k * y j b k) ≠ 0)
    (hx : ∀ i j, j ∈ s i → ∃ a, (∑ k, z j k * x i j a k) = 0)
    (ω : Ω) (hmax : ∀ η, (R η).rank ≤ (R ω).rank) :
    Fintype.card J * (R ω).rank ≤
      (∑ i, q * budget m n (s i).card) * (R ω).rank +
      (sliceError (fun i => copies q (x i)) (fun b => grid y (t b)) R H A B (tensor z) ω).rank := by
  have ht (b : J) : survives (tensor z) (grid y (t b)) = 1 := by
    unfold grid
    rw [tensor_survives]
    exact prod_eq_one fun j _ => ite_eq_right (hy j _)
  have h := slice_bound (fun i => copies q (x i)) (fun b => grid y (t b)) R H A B (tensor z) ω hmax
  simp only [ht, sum_const, card_univ, smul_eq_mul, mul_one] at h
  exact h.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _
    (sum_le_sum fun i _ => count_assigned q z (x i) (s i) (hx i))) _)

theorem assignment_return (x : I → Fin n → Fin m → Plane K) (y : Fin n → Fin m → Plane K)
    (t : J → Word n m) (hR : R ≠ 0) (H : I → Ω →ₗ[K] Ω)
    (A : I → Matrix (U × J) (U × Label q n m) K)
    (B : I → Matrix (W × J) (W × Label q n m) K)
    (z : Fin n → Plane K) (s : I → Finset (Fin n))
    (hy : ∀ j b, (∑ k, z j k * y j b k) ≠ 0)
    (hx : ∀ i j, j ∈ s i → ∃ a, (∑ k, z j k * x i j a k) = 0)
    (he : Returns (fun i => copies q (x i)) (fun b => grid y (t b)) R H A B) :
    Fintype.card J ≤ ∑ i, q * budget m n (s i).card := by
  obtain ⟨ω,hpos,hmax⟩ := max_slice hR
  have h := assignment_slice x y t H A B z s hy hx ω hmax
  rw [he, rank_zero, add_zero] at h
  exact Nat.le_of_mul_le_mul_right h hpos

theorem common_return (x : I → Fin n → Fin m → Plane K) (y : Fin n → Fin m → Plane K)
    (t : J → Word n m) (hR : R ≠ 0) (H : I → Ω →ₗ[K] Ω)
    (A : I → Matrix (U × J) (U × Label q n m) K)
    (B : I → Matrix (W × J) (W × Label q n m) K)
    (h : ∀ j, ∃ w : Plane K, (∀ b, (∑ k, w k * y j b k) ≠ 0) ∧
      ∀ i, ∃ a, (∑ k, w k * x i j a k) = 0)
    (he : Returns (fun i => copies q (x i)) (fun b => grid y (t b)) R H A B) :
    Fintype.card J ≤ Fintype.card I * (q * (m-1)^n) := by
  choose z hy hx using h
  simpa [budget] using assignment_return x y t hR H A B z (fun _ => univ) hy
    (fun i j _ => hx j i) he

theorem projective_slice {x y : Fin m → Plane K} (hx : Configuration x)
    (hy : Configuration y) (hne : ¬ Equivalent x y)
    (g : I → Fin n → Plane K ≃ₗ[K] Plane K) (t : J → Word n m)
    (H : I → Ω →ₗ[K] Ω) (A : I → Matrix (U × J) (U × Label q n m) K)
    (B : I → Matrix (W × J) (W × Label q n m) K)
    (s : I → Finset (Fin n)) (d : Fin n → I) (hd : ∀ i j, j ∈ s i → d j = i)
    (ω : Ω) (hmax : ∀ η, (R η).rank ≤ (R ω).rank) :
    ∃ z : Fin n → Plane K, Fintype.card J * (R ω).rank ≤
      (∑ i, q * budget m n (s i).card) * (R ω).rank +
      (sliceError (fun i => copies q (mapped x g i)) (fun b => grid (fun _ => y) (t b))
        R H A B (tensor z) ω).rank := by
  choose a ha using fun j => exists_outside hx hy hne (g (d j) j)
  refine ⟨fun j => perp (g (d j) j (x (a j))),
    assignment_slice _ _ _ _ _ _ _ _ ha ?_ ω hmax⟩
  intro i j h
  exact ⟨a j, by rw [hd i j h]; exact perp_self _⟩

theorem projective_return {x y : Fin m → Plane K} (hx : Configuration x)
    (hy : Configuration y) (hne : ¬ Equivalent x y)
    (g : I → Fin n → Plane K ≃ₗ[K] Plane K) (t : J → Word n m)
    (hR : R ≠ 0) (H : I → Ω →ₗ[K] Ω) (A : I → Matrix (U × J) (U × Label q n m) K)
    (B : I → Matrix (W × J) (W × Label q n m) K)
    (s : I → Finset (Fin n)) (d : Fin n → I) (hd : ∀ i j, j ∈ s i → d j = i)
    (he : Returns (fun i => copies q (mapped x g i))
      (fun b => grid (fun _ => y) (t b)) R H A B) :
    Fintype.card J ≤ ∑ i, q * budget m n (s i).card := by
  obtain ⟨ω,hpos,hmax⟩ := max_slice hR
  obtain ⟨z,h⟩ := projective_slice hx hy hne g t H A B s d hd ω hmax
  rw [he, rank_zero, add_zero] at h
  exact Nat.le_of_mul_le_mul_right h hpos

theorem two_slice {x y : Fin m → Plane K} (hx : Configuration x)
    (hy : Configuration y) (hne : ¬ Equivalent x y)
    (g : Bool → Fin n → Plane K ≃ₗ[K] Plane K) (t : J → Word n m)
    (H : Bool → Ω →ₗ[K] Ω) (A : Bool → Matrix (U × J) (U × Label q n m) K)
    (B : Bool → Matrix (W × J) (W × Label q n m) K) (k : ℕ) (hk : k ≤ n)
    (ω : Ω) (hmax : ∀ η, (R η).rank ≤ (R ω).rank) :
    ∃ z : Fin n → Plane K, Fintype.card J * (R ω).rank ≤
      (q * budget m n k + q * budget m n (n-k)) * (R ω).rank +
      (sliceError (fun i => copies q (mapped x g i)) (fun b => grid (fun _ => y) (t b))
        R H A B (tensor z) ω).rank := by
  obtain ⟨s,_,hs⟩ := Finset.exists_subset_card_eq
    (show k ≤ (univ : Finset (Fin n)).card by simpa)
  let S : Bool → Finset (Fin n) := fun i => if i then s else sᶜ
  let d : Fin n → Bool := fun j => decide (j ∈ s)
  have hd : ∀ i j, j ∈ S i → d j = i := by
    intro i j
    cases i <;> simp [S, d]
  simpa [S, hs, Finset.card_compl] using projective_slice hx hy hne g t H A B S d hd ω hmax

theorem five_return {x y : Fin 4 → Plane K} (hx : Configuration x)
    (hy : Configuration y) (hne : ¬ Equivalent x y) (hn : 5 ≤ n)
    (g : Bool → Fin n → Plane K ≃ₗ[K] Plane K) (t : J → Word n 4)
    (hR : R ≠ 0) (H : Bool → Ω →ₗ[K] Ω) (A : Bool → Matrix (U × J) (U × Label q n 4) K)
    (B : Bool → Matrix (W × J) (W × Label q n 4) K)
    (he : Returns (fun i => copies q (mapped x g i))
      (fun b => grid (fun _ => y) (t b)) R H A B) :
    Fintype.card J ≤ 1008 * q * 4^(n-5) := by
  obtain ⟨ω,hpos,hmax⟩ := max_slice hR
  obtain ⟨z,h⟩ := two_slice hx hy hne g t H A B 3 (by omega) ω hmax
  rw [he, rank_zero, add_zero] at h
  exact (Nat.le_of_mul_le_mul_right h hpos).trans (five_cost q n hn)

theorem five_slice {x y : Fin 4 → Plane K} (hx : Configuration x)
    (hy : Configuration y) (hne : ¬ Equivalent x y) (hn : 5 ≤ n)
    (g : Bool → Fin n → Plane K ≃ₗ[K] Plane K) (H : Bool → Ω →ₗ[K] Ω)
    (A : Bool → Matrix (U × Label q n 4) (U × Label q n 4) K)
    (B : Bool → Matrix (W × Label q n 4) (W × Label q n 4) K)
    (ω : Ω) (hmax : ∀ η, (R η).rank ≤ (R ω).rank) :
    ∃ z : Fin n → Plane K, 16 * q * 4^(n-5) * (R ω).rank ≤
      (sliceError (fun i => copies q (mapped x g i)) (copies q (fun _ => y))
        R H A B (tensor z) ω).rank := by
  obtain ⟨z,h⟩ := two_slice hx hy hne g Prod.snd H A B 3 (by omega) ω hmax
  simp only [Word, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] at h
  have he : q * 4^n = 1008 * q * 4^(n-5) + 16 * q * 4^(n-5) := by
    rw [show 4^n = 4^5 * 4^(n-5) by rw [← pow_add, Nat.add_sub_of_le hn]]
    ring
  rw [he, add_mul] at h
  exact ⟨z, Nat.le_of_add_le_add_left
    (h.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (five_cost q n hn)) _))⟩

theorem five_no_return {x y : Fin 4 → Plane K} (hx : Configuration x)
    (hy : Configuration y) (hne : ¬ Equivalent x y) (hn : 5 ≤ n) (hq : 0 < q)
    (g : Bool → Fin n → Plane K ≃ₗ[K] Plane K) (hR : R ≠ 0) (H : Bool → Ω →ₗ[K] Ω)
    (A : Bool → Matrix (U × Label q n 4) (U × Label q n 4) K)
    (B : Bool → Matrix (W × Label q n 4) (W × Label q n 4) K) :
    ¬ Returns (fun i => copies q (mapped x g i)) (copies q (fun _ => y)) R H A B := by
  intro he
  obtain ⟨ω,hpos,hmax⟩ := max_slice hR
  obtain ⟨z,h⟩ := five_slice hx hy hne hn g H A B ω hmax
  rw [he, rank_zero] at h
  exact (Nat.not_lt_of_ge h) (Nat.mul_pos
    (Nat.mul_pos (Nat.mul_pos (by decide) hq) (pow_pos (by decide) _)) hpos)

end
end ATG.Projective
