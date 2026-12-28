module

public import ATG.E.Singular
public import ATG.E.Frames

/-! A single summand cannot change the configuration, even at length three. -/

@[expose] public section

namespace ATG.Projective
open Matrix Finset

variable {K : Type*} [Field K] {x y : Fin 4 → Plane K} {n : ℕ}

theorem count_grid (z : Fin n → Plane K) (v : Fin n → Fin 4 → Plane K) :
    (∑ w, survives (tensor z) (grid v w)) = ∏ j, live (z j) (v j) := by
  simp only [grid, tensor_survives, live, Fintype.prod_sum (κ := fun _ => Fin 4)]

theorem one_strict (hx : Configuration x) (hy : Configuration y) (hne : ¬ Equivalent x y)
    (hn : 0 < n) (g : Fin n → Plane K →ₗ[K] Plane K) :
    ∃ z : Fin n → Plane K,
      (∑ w, survives (tensor z) (grid (fun j => g j ∘ x) w)) <
      ∑ w, survives (tensor z) (grid (fun _ => y) w) := by
  choose z hz h using fun j => choose_digit hx hy hne (g j)
  refine ⟨z, ?_⟩
  rw [count_grid,count_grid]
  have he : (∏ j, 4 * live (z j) (g j ∘ x)) ≤ ∏ j, 3 * live (z j) y :=
    Finset.prod_le_prod fun j _ => h j
  simp only [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin] at he
  have hb : 0 < ∏ j, live (z j) y := Nat.pos_of_ne_zero
    (prod_ne_zero_iff.mpr fun j _ => Nat.ne_of_gt ((by decide : 0 < 3).trans_le (hz j)))
  have h' := he.trans_lt (Nat.mul_lt_mul_of_pos_right
    (Nat.pow_lt_pow_left (by decide : 3 < 4) hn.ne') hb)
  exact Nat.lt_of_mul_lt_mul_left h'

theorem one_impossible (hx : Configuration x) (hy : Configuration y) (hne : ¬ Equivalent x y)
    (hn : 0 < n) (g : Fin n → Plane K →ₗ[K] Plane K)
    (A B : Matrix (Word n 4) (Word n 4) K) :
    diagonal (grid (fun _ : Fin n => y)) ≠ image (grid (fun j => g j ∘ x)) A B := by
  intro he
  obtain ⟨z,hz⟩ := one_strict hx hy hne hn g
  have h := exact_test_bound (scalar (tensor z)) (fun _ : Unit => grid (fun j => g j ∘ x))
    (grid (fun _ => y)) (fun _ => A) (fun _ => B) (by simpa using he)
  simp only [rank_scalar,Fintype.sum_unique] at h
  exact hz.not_ge h

theorem three_words : Fintype.card (Word 3 4) = 64 ∧
    Fintype.card (Bool × Word 3 4) = 128 := by simp [Word]

end ATG.Projective
