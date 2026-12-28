module

public import ATG.E.Catalyst

/-! Singular digit maps in the exact two-term problem. -/

@[expose] public section

namespace ATG.Projective
open Matrix Finset
noncomputable section

variable {K U W Ω : Type*} [Field K] {m n p q : ℕ}

def live (z : Plane K) (x : Fin m → Plane K) : ℕ := ∑ a, survives z (x a)

theorem live_positive {y : Fin 4 → Plane K} (hy : Configuration y)
    {z : Plane K} (hz : z ≠ 0) : 3 ≤ live z y := by
  classical
  let P := fun a => (∑ k, z k * y a k) = 0
  have h1 (a) (ha : P a) : ∃ c : K, perp z = c • y a := by
    apply perp_zero (hy.1 a)
    have he : (∑ k, perp (perp z) k * y a k) = -(∑ k, z k * y a k) := by
      simp [perp, add_comm]
    rw [he, ha, neg_zero]
  have h2 : perp z ≠ 0 := by
    intro h
    apply hz
    funext b
    cases b
    · simpa [perp] using congrFun h true
    · simpa [perp] using congrFun h false
  have h3 : (univ.filter P).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    obtain ⟨c,hc⟩ := h1 a (mem_filter.mp ha).2
    obtain ⟨d,hd⟩ := h1 b (mem_filter.mp hb).2
    have hc' : c ≠ 0 := by intro he; exact h2 (hc.trans (by rw [he, zero_smul]))
    apply hy.2 a b (c⁻¹ * d)
    rw [mul_smul, ← hd, hc, inv_smul_smul₀ hc']
  have he : live z y = (univ.filter (fun a => ¬P a)).card := by
    rw [live, Finset.card_filter]
    refine Finset.sum_congr rfl fun a _ => ?_
    unfold survives P
    split <;> simp_all only
  rw [he]
  have h4 := card_filter_add_card_filter_not (s := univ) P
  rw [card_univ, Fintype.card_fin] at h4
  omega

theorem singular_annihilator (x : Fin 4 → Plane K) (g : Plane K →ₗ[K] Plane K)
    (hg : ¬ Function.Bijective g) :
    ∃ z : Plane K, z ≠ 0 ∧ live z (g ∘ x) = 0 := by
  have hr : g.range < ⊤ := lt_top_iff_ne_top.mpr fun h => by
    have hs := LinearMap.range_eq_top.mp h
    exact hg ⟨LinearMap.injective_iff_surjective.mpr hs, hs⟩
  obtain ⟨f,hf,hker⟩ := Submodule.exists_le_ker_of_lt_top _ hr
  let z : Plane K := fun k => f ((Pi.basisFun K Bool) k)
  have he (v : Plane K) : (∑ k, z k * v k) = f v := by
    conv => rhs; rw [← (Pi.basisFun K Bool).sum_repr v]
    simp [z, mul_comm]
  refine ⟨z, ?_, ?_⟩
  · intro hz
    apply hf
    apply LinearMap.ext
    intro v
    rw [← he, hz]
    simp
  · apply Finset.sum_eq_zero
    intro a _
    unfold survives
    rw [he]
    exact ite_eq_left (hker (LinearMap.mem_range_self g _))

theorem choose_digit {x y : Fin 4 → Plane K} (hx : Configuration x)
    (hy : Configuration y) (hne : ¬ Equivalent x y) (g : Plane K →ₗ[K] Plane K) :
    ∃ z : Plane K, 3 ≤ live z y ∧ 4 * live z (g ∘ x) ≤ 3 * live z y := by
  by_cases hg : Function.Bijective g
  · obtain ⟨a,ha⟩ := exists_outside hx hy hne (LinearEquiv.ofBijective g hg)
    let z := perp (g (x a))
    have h4 : live z y = 4 := by
      have he (b) : survives z (y b) = 1 := ite_eq_right (ha b)
      simp [live, he]
    have h3 : live z (g ∘ x) ≤ 3 :=
      count_digit_miss (m := 4) (x := g ∘ x) ⟨a, perp_self _⟩
    exact ⟨z, by omega, by omega⟩
  · obtain ⟨z,hz,h0⟩ := singular_annihilator x g hg
    exact ⟨z,live_positive hy hz, by simp [h0]⟩

def linearGrid (x : Fin 4 → Plane K) (g : Bool → Fin n → Plane K →ₗ[K] Plane K) :
    Bool → Fin n → Fin 4 → Plane K := fun i j => g i j ∘ x

theorem singular_ratio {a b : ℕ} (hn : 4 ≤ n)
    (h : 3 * 4^(n-1) * a ≤ 4 * 3^(n-1) * b) : 16 * a ≤ 9 * b := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [show 4 + t - 1 = 3 + t by omega, pow_add, pow_add] at h
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 12 * 4^t by
    exact Nat.mul_pos (by decide) (pow_pos (by decide) _))
  calc
    _ = 3 * (4^3 * 4^t) * a := by ring
    _ ≤ _ := h
    _ ≤ 4 * (3^3 * 4^t) * b :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)))
    _ = _ := by ring

theorem singular_product_bound {x y : Fin 4 → Plane K} (hx : Configuration x)
    (hy : Configuration y) (hne : ¬ Equivalent x y)
    (g : Bool → Fin n → Plane K →ₗ[K] Plane K) (i : Bool) (j : Fin n)
    (hg : ¬ Function.Bijective (g i j)) :
    ∃ z : Fin n → Plane K, 0 < ∏ k, live (z k) y ∧
      3 * 4^(n-1) * (∑ l, ∏ k, live (z k) (linearGrid x g l k)) ≤
        4 * 3^(n-1) * ∏ k, live (z k) y := by
  obtain ⟨z0,hz0,hzero⟩ := singular_annihilator x (g i j) hg
  choose w hw hw' using fun k => choose_digit hx hy hne (g (!i) k)
  let z := fun k => if k = j then z0 else w k
  let a := fun k => live (z k) (linearGrid x g (!i) k)
  let b := fun k => live (z k) y
  have hb (k) : 3 ≤ b k := by
    by_cases h : k = j
    · simpa [b,z,h] using live_positive hy hz0
    · simpa [b,z,h] using hw k
  have hprod : (∏ k ∈ univ.erase j, 4 * a k) ≤ ∏ k ∈ univ.erase j, 3 * b k := by
    apply Finset.prod_le_prod
    intro k hk
    simpa [a,b,z,linearGrid,(mem_erase.mp hk).1] using hw' k
  simp only [prod_mul_distrib, prod_const, card_erase_of_mem (mem_univ j), card_univ,
    Fintype.card_fin] at hprod
  have hj : 3 * a j ≤ 4 * b j := by
    have h4 : a j ≤ 4 := count_digit ..
    have := hb j
    omega
  have h0 : (∏ k, live (z k) (linearGrid x g i k)) = 0 :=
    prod_eq_zero (mem_univ j) (by simpa [z,linearGrid] using hzero)
  refine ⟨z, Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun k _ =>
    Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0 < 3) (hb k))), ?_⟩
  have hs : (∑ l, ∏ k, live (z k) (linearGrid x g l k)) = ∏ k, a k := by
    cases i <;> simp [a,h0]
  rw [hs]
  change 3 * 4^(n-1) * (∏ k, a k) ≤ 4 * 3^(n-1) * (∏ k, b k)
  rw [← mul_prod_erase _ a (mem_univ j), ← mul_prod_erase _ b (mem_univ j)]
  calc
    _ = 3 * a j * (4^(n-1) * ∏ k ∈ univ.erase j, a k) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul hj hprod
    _ = _ := by ac_rfl

theorem singular_product {x y : Fin 4 → Plane K} (hx : Configuration x)
    (hy : Configuration y) (hne : ¬ Equivalent x y) (hn : 4 ≤ n)
    (g : Bool → Fin n → Plane K →ₗ[K] Plane K) (i : Bool) (j : Fin n)
    (hg : ¬ Function.Bijective (g i j)) :
    ∃ z : Fin n → Plane K, 0 < ∏ k, live (z k) y ∧
      16 * (∑ l, ∏ k, live (z k) (linearGrid x g l k)) ≤ 9 * ∏ k, live (z k) y := by
  obtain ⟨z,hpos,hr⟩ := singular_product_bound hx hy hne g i j hg
  exact ⟨z,hpos,singular_ratio hn hr⟩

theorem singular_count_ratio {l r : ℕ} (x y : Fin 4 → Plane K) (q p : ℕ)
    (g : Bool → Fin n → Plane K →ₗ[K] Plane K) (z : Fin n → Plane K)
    (hpos : 0 < ∏ k, live (z k) y)
    (hr : l * (∑ l, ∏ k, live (z k) (linearGrid x g l k)) ≤ r * ∏ k, live (z k) y)
    (he : (∑ a, survives (tensor z) (copies p (fun _ => y) a)) ≤
      ∑ i, ∑ a, survives (tensor z) (copies q (linearGrid x g i) a)) :
    l * p ≤ r * q := by
  simp only [count_copies, ← Finset.mul_sum] at he
  apply Nat.le_of_mul_le_mul_right _ hpos
  calc
    _ = l * (p * ∏ k, live (z k) y) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left l he
    _ = q * (l * (∑ i, ∏ k, live (z k) (linearGrid x g i k))) := by
      unfold live
      ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left q hr
    _ = _ := by ac_rfl

theorem singular_counts (x y : Fin 4 → Plane K) (q p : ℕ)
    (g : Bool → Fin n → Plane K →ₗ[K] Plane K) (z : Fin n → Plane K)
    (hpos : 0 < ∏ k, live (z k) y)
    (hr : 16 * (∑ l, ∏ k, live (z k) (linearGrid x g l k)) ≤ 9 * ∏ k, live (z k) y)
    (he : (∑ a, survives (tensor z) (copies p (fun _ => y) a)) ≤
      ∑ i, ∑ a, survives (tensor z) (copies q (linearGrid x g i) a)) :
    16 * p ≤ 9 * q := by
  exact singular_count_ratio x y q p g z hpos hr he

theorem singular_exact {x y : Fin 4 → Plane K} (hx : Configuration x)
    (hy : Configuration y) (hne : ¬ Equivalent x y) (hn : 4 ≤ n)
    (g : Bool → Fin n → Plane K →ₗ[K] Plane K) (i : Bool) (j : Fin n)
    (hg : ¬ Function.Bijective (g i j))
    (A B : Bool → Matrix (Label p n 4) (Label q n 4) K)
    (he : diagonal (copies p (fun _ : Fin n => y)) =
      ∑ i, image (copies q (linearGrid x g i)) (A i) (B i)) :
    16 * p ≤ 9 * q := by
  obtain ⟨z,hpos,hr⟩ := singular_product hx hy hne hn g i j hg
  have h := count_bound (tensor z) (fun i => copies q (linearGrid x g i))
    (copies p (fun _ => y)) A B
  rw [he, sub_self, cutRank_zero, add_zero] at h
  exact singular_counts x y q p g z hpos hr h

theorem five_linear_impossible {x y : Fin 4 → Plane K} (hx : Configuration x)
    (hy : Configuration y) (hne : ¬ Equivalent x y) (hn : 5 ≤ n) (hq : 0 < q)
    (g : Bool → Fin n → Plane K →ₗ[K] Plane K)
    (A B : Bool → Matrix (Label q n 4) (Label q n 4) K) :
    diagonal (copies q (fun _ : Fin n => y)) ≠
      ∑ i, image (copies q (linearGrid x g i)) (A i) (B i) := by
  intro he
  by_cases hb : ∀ i j, Function.Bijective (g i j)
  · exact five_impossible hx hy hne hn hq (fun i j => LinearEquiv.ofBijective _ (hb i j)) A B he
  · push Not at hb
    obtain ⟨i,j,hg⟩ := hb
    have := singular_exact hx hy hne (by omega) g i j hg A B he
    omega

variable [AddCommGroup Ω] [Module K Ω] [Fintype U] [Fintype W] {R : Ω →ₗ[K] Matrix U W K}

theorem singular_return {x y : Fin 4 → Plane K} (hx : Configuration x)
    (hy : Configuration y) (hne : ¬ Equivalent x y) (hn : 4 ≤ n)
    (g : Bool → Fin n → Plane K →ₗ[K] Plane K) (i : Bool) (j : Fin n)
    (hg : ¬ Function.Bijective (g i j)) (hR : R ≠ 0) (H : Bool → Ω →ₗ[K] Ω)
    (A : Bool → Matrix (U × Label p n 4) (U × Label q n 4) K)
    (B : Bool → Matrix (W × Label p n 4) (W × Label q n 4) K)
    (he : Returns (fun i => copies q (linearGrid x g i)) (copies p (fun _ => y)) R H A B) :
    16 * p ≤ 9 * q := by
  obtain ⟨z,hpos,hr⟩ := singular_product hx hy hne hn g i j hg
  exact singular_counts x y q p g z hpos hr (cancel_slice _ _ hR H A B he (tensor z))

theorem five_linear_no_return {x y : Fin 4 → Plane K} (hx : Configuration x)
    (hy : Configuration y) (hne : ¬ Equivalent x y) (hn : 5 ≤ n) (hq : 0 < q)
    (g : Bool → Fin n → Plane K →ₗ[K] Plane K) (hR : R ≠ 0) (H : Bool → Ω →ₗ[K] Ω)
    (A : Bool → Matrix (U × Label q n 4) (U × Label q n 4) K)
    (B : Bool → Matrix (W × Label q n 4) (W × Label q n 4) K) :
    ¬ Returns (fun i => copies q (linearGrid x g i)) (copies q (fun _ => y)) R H A B := by
  intro he
  by_cases hb : ∀ i j, Function.Bijective (g i j)
  · exact five_no_return hx hy hne hn hq
      (fun i j => LinearEquiv.ofBijective _ (hb i j)) hR H A B he
  · push Not at hb
    obtain ⟨i,j,hg⟩ := hb
    have := singular_return hx hy hne (by omega) g i j hg hR H A B he
    omega

theorem five_numbers : budget 4 5 3 = 432 ∧ budget 4 5 2 = 576 ∧
    432 + 576 = 1008 ∧ 4^5 = 1024 ∧ 1024 - 1008 = 16 := by decide

end
end ATG.Projective
