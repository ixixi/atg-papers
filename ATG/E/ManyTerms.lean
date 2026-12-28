module

public import ATG.E.Threshold
public import Mathlib.Data.Nat.Log

/-! The common contraction for arbitrarily many invertible summands. -/

@[expose] public section

namespace ATG.Projective
open Finset Matrix
noncomputable section

variable {K U W Ω : Type*} [Field K] [AddCommGroup Ω] [Module K Ω]
variable [Fintype U] [Fintype W]
variable {n k q t : ℕ} {x y : Fin 4 → Plane K}

theorem equal_groups (ht : 0 < t) (h : t*k ≤ n) :
    ∃ (s : Fin t → Finset (Fin n)) (d : Fin n → Fin t),
      (∀ i, (s i).card = k) ∧ ∀ i j, j ∈ s i → d j = i := by
  classical
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := Fin t × Fin k) (β := Fin n)
    (by simpa using h)
  let g := fun i : Fin t =>
    (⟨fun j : Fin k => f (i,j),fun _ _ he => (Prod.mk.inj (f.injective he)).2⟩ : Fin k ↪ Fin n)
  let : Nonempty (Fin t) := ⟨⟨0,ht⟩⟩
  by_cases hk : 0 < k
  · let : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
    refine ⟨fun i => univ.map (g i),fun j => (Function.invFun f j).1,
      fun i => by simp, fun i j hj => ?_⟩
    obtain ⟨a,_,rfl⟩ := mem_map.mp hj
    exact congrArg Prod.fst (Function.leftInverse_invFun f.injective (i,a))
  · have hk' : k = 0 := by omega
    exact ⟨fun _ => ∅,fun _ => ⟨0,ht⟩,by simp [hk'],by simp⟩

theorem term_count (ht : 0 < t) (hq : 0 < q) (hk : t*k ≤ n)
    (h : q*4^n ≤ t*(q*budget 4 n k)) : 4^k ≤ t*3^k := by
  have hn : k ≤ n := (Nat.le_mul_of_pos_left _ ht).trans hk
  rw [show 4^n = 4^k * 4^(n-k) by rw [← pow_add,Nat.add_sub_of_le hn],budget] at h
  apply Nat.le_of_mul_le_mul_right _ (show 0 < q*4^(n-k) from Nat.mul_pos hq (pow_pos (by decide) _))
  convert h using 1 <;> norm_num <;> ring

theorem log_terms (h : ∀ k, t*k ≤ n → 4^k ≤ t*3^k) : n < t*(3*(Nat.log 2 t+1)) := by
  let l := Nat.log 2 t + 1
  have ht : t < 2^l := Nat.lt_pow_succ_log_self (by decide) _
  by_contra! he
  have hh : 4^(3*l) < 2^l * 3^(3*l) :=
    (h (3*l) he).trans_lt (Nat.mul_lt_mul_of_pos_right ht (pow_pos (by decide) _))
  rw [pow_mul,pow_mul,← mul_pow] at hh
  exact hh.not_ge (Nat.pow_le_pow_left (by decide) _)

theorem invertible_terms (hx : Configuration x) (hy : Configuration y)
    (hne : ¬ Equivalent x y) (ht : 0 < t) (hq : 0 < q)
    (g : Fin t → Fin n → Plane K ≃ₗ[K] Plane K)
    (A B : Fin t → Matrix (Label q n 4) (Label q n 4) K)
    (he : diagonal (copies q (fun _ : Fin n => y)) =
      ∑ i, image (copies q (mapped x g i)) (A i) (B i)) :
    (∀ k, t*k ≤ n → 4^k ≤ t*3^k) ∧ n < t*(3*(Nat.log 2 t+1)) := by
  suffices ∀ k, t*k ≤ n → 4^k ≤ t*3^k from ⟨this,log_terms this⟩
  intro k hk
  obtain ⟨s,d,hs,hd⟩ := equal_groups ht hk
  have hz : residual (mapped x g) (fun _ => y) Prod.snd A B = 0 := sub_eq_zero.mpr he
  apply term_count ht hq hk
  simpa [Word,hz,cutRank_zero,hs] using projective_bound hx hy hne g Prod.snd A B s d hd

theorem invertible_returns (hx : Configuration x) (hy : Configuration y)
    (hne : ¬ Equivalent x y) (ht : 0 < t) (hq : 0 < q)
    (g : Fin t → Fin n → Plane K ≃ₗ[K] Plane K)
    {R : Ω →ₗ[K] Matrix U W K} (hR : R ≠ 0) (H : Fin t → Ω →ₗ[K] Ω)
    (A : Fin t → Matrix (U × Label q n 4) (U × Label q n 4) K)
    (B : Fin t → Matrix (W × Label q n 4) (W × Label q n 4) K)
    (he : Returns (fun i => copies q (mapped x g i)) (copies q (fun _ : Fin n => y)) R H A B) :
    (∀ k, t*k ≤ n → 4^k ≤ t*3^k) ∧ n < t*(3*(Nat.log 2 t+1)) := by
  suffices ∀ k, t*k ≤ n → 4^k ≤ t*3^k from ⟨this,log_terms this⟩
  intro k hk
  obtain ⟨s,d,hs,hd⟩ := equal_groups ht hk
  apply term_count ht hq hk
  simpa [Word,hs] using projective_return hx hy hne g Prod.snd hR H A B s d hd he

end
end ATG.Projective
