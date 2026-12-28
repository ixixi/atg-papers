module

public import ATG.E.Boundary

/-! Multiplicities on the two label legs, for equal and unequal counts. -/

@[expose] public section

namespace ATG.Projective
open Finset Matrix
noncomputable section

variable {K : Type*} [Field K] {n d q p k : ℕ}

/-- With identity action on the scalar leg the same matrices work in both directions. -/
theorem shared_iff {X C : Type} [DecidableEq X] [Fintype X] [Fintype C]
    (v : Bool → X → C → K) (w : X → C → K)
    (A B : Bool → Matrix (Fin d × X) (Fin d × X) K) :
    Returns v w (shared d) (fun _ => LinearMap.id) A B ↔
      diagonal (fun i : Fin d × X => w i.2) =
        ∑ j, image (fun i : Fin d × X => v j i.2) (A j) (B j) := by
  refine ⟨?_, shared_return v w A B⟩
  intro h
  classical
  ext b c u
  let z := fun i : C => if i = u then (1 : K) else 0
  have he : applyScalar z 1 (diagonal (fun i : Fin d × X => w i.2)) =
      applyScalar z 1 (∑ j, image (fun i : Fin d × X => v j i.2) (A j) (B j)) := by
    rw [shared_slice, map_sum]
    simpa only [shared_image, LinearMap.id_apply] using sub_eq_zero.mp (h z 1)
  simpa [applyScalar, z, ite_mul] using congrArg (fun M => M b c) he

variable {x y : Fin 4 → Plane K}

/-- Length-dependent product estimate for a singular digit, now at arbitrary multiplicities. -/
theorem singular_decay (hx : Configuration x) (hy : Configuration y) (hne : ¬ Equivalent x y)
    (hn : 2 ≤ n) (g : Bool → Fin n → Plane K →ₗ[K] Plane K) (i : Bool) (j : Fin n)
    (hg : ¬ Function.Bijective (g i j))
    (he : ∀ z : Space K n, (∑ a, survives z (copies p (fun _ => y) a)) ≤
      ∑ l, ∑ a, survives z (copies q (linearGrid x g l) a)) :
    4^(n-2) * p ≤ 3^(n-2) * q := by
  obtain ⟨z,hpos,hr⟩ := singular_product_bound hx hy hne g i j hg
  have h := singular_count_ratio x y q p g z hpos hr (he (tensor z))
  rw [show n-1 = n-2+1 by omega, pow_succ, pow_succ] at h
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 12)
  convert h using 1 <;> ring

theorem budget_decreases {u v : ℕ} (hu : u ≤ v) (hv : v ≤ n) :
    budget 4 n v ≤ budget 4 n u := by
  simp only [budget, show 4-1 = 3 by decide]
  conv => lhs; lhs; rw [show v = u + (v-u) by omega, pow_add]
  rw [mul_assoc, show n-u = (v-u) + (n-v) by omega, pow_add]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _))

theorem split_of_singular (hn : 4 ≤ n) (hk : k ≤ n) (h : 4^(n-2) * p ≤ 3^(n-2) * q) :
    p * 4^n ≤ q * budget 4 n k + q * budget 4 n (n-k) := by
  have hb : p * 4^n ≤ q * budget 4 n (n-2) := by
    unfold budget
    rw [show 4-1 = 3 by decide, show n-(n-2) = 2 by omega]
    conv => lhs; rhs; rw [show n = n-2+2 by omega, pow_add]
    convert Nat.mul_le_mul_right (4^2) h using 1 <;> ring
  by_cases hu : k ≤ n-2
  · exact (hb.trans (Nat.mul_le_mul_left q (budget_decreases hu (by omega)))).trans
      (Nat.le_add_right _ _)
  · exact (hb.trans (Nat.mul_le_mul_left q (budget_decreases (u := n-k) (by omega)
      (by omega)))).trans (Nat.le_add_left _ _)

theorem singular_exact_rate (hx : Configuration x) (hy : Configuration y) (hne : ¬ Equivalent x y)
    (hn : 2 ≤ n) (g : Bool → Fin n → Plane K →ₗ[K] Plane K)
    (i : Bool) (j : Fin n) (hg : ¬ Function.Bijective (g i j))
    (A B : Bool → Matrix (Label p n 4) (Label q n 4) K)
    (he : diagonal (copies p (fun _ : Fin n => y)) =
      ∑ i, image (copies q (linearGrid x g i)) (A i) (B i)) :
    4^(n-2) * p ≤ 3^(n-2) * q := by
  apply singular_decay hx hy hne hn g i j hg
  intro z
  have h := count_bound z (fun l => copies q (linearGrid x g l)) (copies p (fun _ => y)) A B
  rwa [he, sub_self, cutRank_zero, add_zero] at h

theorem exact_split (hx : Configuration x) (hy : Configuration y) (hne : ¬ Equivalent x y)
    (hn : 4 ≤ n) (g : Bool → Fin n → Plane K →ₗ[K] Plane K)
    (A B : Bool → Matrix (Label p n 4) (Label q n 4) K)
    (he : diagonal (copies p (fun _ : Fin n => y)) =
      ∑ i, image (copies q (linearGrid x g i)) (A i) (B i)) (k : ℕ) (hk : k ≤ n) :
    p * 4^n ≤ q * budget 4 n k + q * budget 4 n (n-k) := by
  by_cases hb : ∀ i j, Function.Bijective (g i j)
  · let G := fun i j => LinearEquiv.ofBijective _ (hb i j)
    have hz : residual (mapped x G) (fun _ => y) Prod.snd A B = 0 := sub_eq_zero.mpr he
    simpa [Word,hz] using two_bound hx hy hne G Prod.snd A B k hk
  push Not at hb
  obtain ⟨i,j,hg⟩ := hb
  exact split_of_singular hn hk (singular_exact_rate hx hy hne (by omega) g i j hg A B he)

variable {U W Ω : Type*} [Fintype U] [Fintype W] [AddCommGroup Ω] [Module K Ω]
variable {R : Ω →ₗ[K] Matrix U W K}

theorem singular_return_rate (hx : Configuration x) (hy : Configuration y) (hne : ¬ Equivalent x y)
    (hn : 2 ≤ n) (g : Bool → Fin n → Plane K →ₗ[K] Plane K)
    (i : Bool) (j : Fin n) (hg : ¬ Function.Bijective (g i j))
    (hR : R ≠ 0) (H : Bool → Ω →ₗ[K] Ω)
    (A : Bool → Matrix (U × Label p n 4) (U × Label q n 4) K)
    (B : Bool → Matrix (W × Label p n 4) (W × Label q n 4) K)
    (he : Returns (fun i => copies q (linearGrid x g i)) (copies p (fun _ => y)) R H A B) :
    4^(n-2) * p ≤ 3^(n-2) * q := by
  exact singular_decay hx hy hne hn g i j hg (cancel_slice _ _ hR H A B he)

theorem return_split (hx : Configuration x) (hy : Configuration y) (hne : ¬ Equivalent x y)
    (hn : 4 ≤ n) (g : Bool → Fin n → Plane K →ₗ[K] Plane K)
    (hR : R ≠ 0) (H : Bool → Ω →ₗ[K] Ω)
    (A : Bool → Matrix (U × Label p n 4) (U × Label q n 4) K)
    (B : Bool → Matrix (W × Label p n 4) (W × Label q n 4) K)
    (he : Returns (fun i => copies q (linearGrid x g i)) (copies p (fun _ => y)) R H A B)
    (k : ℕ) (hk : k ≤ n) :
    p * 4^n ≤ q * budget 4 n k + q * budget 4 n (n-k) := by
  by_cases hb : ∀ i j, Function.Bijective (g i j)
  · let G := fun i j => LinearEquiv.ofBijective _ (hb i j)
    obtain ⟨ω,hpos,hmax⟩ := max_slice hR
    obtain ⟨z,h⟩ := two_slice hx hy hne G Prod.snd H A B k hk ω hmax
    have hz : Returns (fun i => copies q (mapped x G i))
        (fun b : Label p n 4 => grid (fun _ => y) b.2) R H A B := he
    rw [hz, rank_zero, add_zero] at h
    simpa [Word] using Nat.le_of_mul_le_mul_right h hpos
  push Not at hb
  obtain ⟨i,j,hg⟩ := hb
  exact split_of_singular hn hk (singular_return_rate hx hy hne (by omega) g i j hg hR H A B he)

theorem four_rate
    (h : ∀ k ≤ 4, p * 4^4 ≤ q * budget 4 4 k + q * budget 4 4 (4-k)) :
    8 * p ≤ 9 * q := by
  have hh := h 2 (by decide)
  norm_num [budget] at hh
  omega

theorem five_rate (hn : 5 ≤ n)
    (h : ∀ k ≤ n, p * 4^n ≤ q * budget 4 n k + q * budget 4 n (n-k)) :
    64 * p ≤ 63 * q := by
  have hh := (h 3 (by omega)).trans (five_cost q n hn)
  rw [show 4^n = 4^5 * 4^(n-5) by rw [← pow_add, Nat.add_sub_of_le hn]] at hh
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 16 * 4^(n-5) from
    Nat.mul_pos (by decide) (pow_pos (by decide) _))
  convert hh using 1 <;> ring

end
end ATG.Projective
