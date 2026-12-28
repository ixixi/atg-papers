module

public import ATG.D.RankTest
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! Product covectors, overlapping assignments of digits, and exact transformations. -/

@[expose] public section

namespace ATG.Projective
open Matrix Finset
noncomputable section

abbrev Plane (K : Type*) := Bool → K
abbrev Word (n m : ℕ) := Fin n → Fin m
abbrev Label (q n m : ℕ) := Fin q × Word n m
abbrev Space (K : Type*) (n : ℕ) := (Fin n → Bool) → K

variable {K I J : Type*} [Field K] {m n q : ℕ}

def Configuration (x : Fin m → Plane K) : Prop :=
  (∀ a, x a ≠ 0) ∧ ∀ a b (c : K), x a = c • x b → a = b

def Equivalent (x y : Fin m → Plane K) : Prop :=
  ∃ (g : Plane K ≃ₗ[K] Plane K) (σ : Equiv.Perm (Fin m)) (c : Fin m → K),
    (∀ a, c a ≠ 0) ∧ ∀ a, g (x a) = c a • y (σ a)

def perp (x : Plane K) : Plane K := fun b => if b then x false else -x true

theorem perp_self (x : Plane K) : (∑ b, perp x b * x b) = 0 := by
  simp [perp, mul_comm]

theorem perp_zero {x y : Plane K} (hy : y ≠ 0)
    (h : (∑ b, perp x b * y b) = 0) : ∃ c : K, x = c • y := by
  have he : x false * y true = x true * y false := by
    simpa [perp, Fintype.sum_bool, sub_eq_add_neg, ← sub_eq_zero] using h
  by_cases ht : y true = 0
  · have hf : y false ≠ 0 := by
      intro h0
      apply hy
      funext b
      cases b <;> assumption
    refine ⟨x false / y false, ?_⟩
    funext b
    cases b
    · simp [hf]
    · simp only [Pi.smul_apply, smul_eq_mul]
      field_simp
      exact he.symm
  · refine ⟨x true / y true, ?_⟩
    funext b
    cases b
    · simp only [Pi.smul_apply, smul_eq_mul]
      field_simp
      exact he
    · simp [ht]

/-- For each actual invertible map there is a source point missed by the entire target. -/
theorem exists_outside {x y : Fin m → Plane K} (hx : Configuration x) (hy : Configuration y)
    (hne : ¬ Equivalent x y) (g : Plane K ≃ₗ[K] Plane K) :
    ∃ a, ∀ b, (∑ k, perp (g (x a)) k * y b k) ≠ 0 := by
  classical
  by_contra! h
  apply hne
  choose σ hσ using h
  choose c hc using fun a => perp_zero (hy.1 (σ a)) (hσ a)
  have hn (a) : c a ≠ 0 := by
    intro h0
    apply hx.1 a
    apply g.injective
    rw [hc, h0, zero_smul, map_zero]
  have hi : Function.Injective σ := by
    intro a b hab
    apply hx.2 a b (c a / c b)
    apply g.injective
    rw [map_smul, hc, hc, hab, smul_smul, div_mul_cancel₀ _ (hn b)]
  exact ⟨g, Equiv.ofBijective σ ((Fintype.bijective_iff_injective_and_card σ).2 ⟨hi,rfl⟩),
    c, hn, hc⟩

/-- The coordinates of a pure product on the third leg. -/
def tensor (z : Fin n → Plane K) : Space K n := fun b => ∏ j, z j (b j)

def grid (x : Fin n → Fin m → Plane K) (a : Word n m) : Space K n :=
  tensor fun j => x j (a j)

def copies (q : ℕ) (x : Fin n → Fin m → Plane K) (a : Label q n m) : Space K n :=
  grid x a.2

theorem tensor_pair (z v : Fin n → Plane K) :
    (∑ b, tensor z b * tensor v b) = ∏ j, ∑ k, z j k * v j k := by
  simp only [tensor, Fintype.prod_sum (κ := fun _ => Bool), prod_mul_distrib]

theorem tensor_survives (z v : Fin n → Plane K) :
    survives (tensor z) (tensor v) = ∏ j, survives (z j) (v j) := by
  classical
  unfold survives
  rw [tensor_pair]
  by_cases h : (∏ j, ∑ k, z j k * v j k) = 0
  · rw [ite_eq_left h]
    obtain ⟨j,hj,h0⟩ := Finset.prod_eq_zero_iff.mp h
    symm
    apply Finset.prod_eq_zero hj
    exact ite_eq_left h0
  · rw [ite_eq_right h]
    exact (Finset.prod_eq_one fun j hj => ite_eq_right (Finset.prod_ne_zero_iff.mp h j hj)).symm

theorem count_copies (z : Fin n → Plane K) (x : Fin n → Fin m → Plane K) :
    (∑ a, survives (tensor z) (copies q x a)) = q * ∏ j, ∑ b, survives (z j) (x j b) := by
  simp only [copies, grid, Fintype.sum_prod_type, tensor_survives, sum_const, card_univ,
    Fintype.card_fin, smul_eq_mul]
  rw [Fintype.prod_sum (κ := fun _ => Fin m)]

theorem count_digit (z : Plane K) (x : Fin m → Plane K) :
    (∑ b, survives z (x b)) ≤ m := by
  have h (b : Fin m) (_ : b ∈ univ) : survives z (x b) ≤ 1 := by
    unfold survives
    split <;> decide
  simpa using sum_le_card_nsmul univ (fun b => survives z (x b)) 1 h

theorem count_digit_miss {z : Plane K} {x : Fin m → Plane K}
    (h : ∃ a, (∑ k, z k * x a k) = 0) :
    (∑ b, survives z (x b)) ≤ m - 1 := by
  obtain ⟨a,ha⟩ := h
  have hz : survives z (x a) = 0 := ite_eq_left ha
  rw [← sum_erase_add _ _ (mem_univ a), hz, add_zero]
  have hb (b : Fin m) (_ : b ∈ univ.erase a) : survives z (x b) ≤ 1 := by
    unfold survives
    split <;> decide
  simpa [card_erase_of_mem] using
    sum_le_card_nsmul (univ.erase a) (fun b => survives z (x b)) 1 hb

def budget (m n k : ℕ) : ℕ := (m - 1)^k * m^(n-k)

theorem count_assigned (q : ℕ) (z : Fin n → Plane K) (x : Fin n → Fin m → Plane K)
    (s : Finset (Fin n)) (h : ∀ j ∈ s, ∃ a, (∑ k, z j k * x j a k) = 0) :
    (∑ a, survives (tensor z) (copies q x a)) ≤ q * budget m n s.card := by
  rw [count_copies]
  apply Nat.mul_le_mul_left
  calc
    _ ≤ ∏ j : Fin n, if j ∈ s then m - 1 else m := by
      apply Finset.prod_le_prod
      intro j _
      split
      · exact count_digit_miss (h j ‹_›)
      · exact count_digit ..
    _ = _ := by
      rw [prod_ite]
      have he : (univ.filter fun j => j ∉ s) = sᶜ := by ext; simp
      simp [budget, he, Finset.card_compl]

variable [Fintype I] [Fintype J] [DecidableEq J]

def residual (x : I → Fin n → Fin m → Plane K) (y : Fin n → Fin m → Plane K)
    (t : J → Word n m) (A B : I → Matrix J (Label q n m) K) : Matrix J J (Space K n) :=
  diagonal (fun b => grid y (t b)) - ∑ i, image (copies q (x i)) (A i) (B i)

/-- One covector per digit. Several summands can be charged the same digit. -/
theorem assignment_bound (x : I → Fin n → Fin m → Plane K) (y : Fin n → Fin m → Plane K)
    (t : J → Word n m) (A B : I → Matrix J (Label q n m) K)
    (z : Fin n → Plane K) (s : I → Finset (Fin n))
    (hy : ∀ j b, (∑ k, z j k * y j b k) ≠ 0)
    (hx : ∀ i j, j ∈ s i → ∃ a, (∑ k, z j k * x i j a k) = 0) :
    Fintype.card J ≤ (∑ i, q * budget m n (s i).card) + cutRank (residual x y t A B) := by
  have ht (b : J) : survives (tensor z) (grid y (t b)) = 1 := by
    unfold grid
    rw [tensor_survives]
    exact prod_eq_one fun j _ => ite_eq_right (hy j _)
  have h := count_bound (tensor z) (fun i => copies q (x i)) (fun b => grid y (t b)) A B
  simp only [ht, sum_const, card_univ, smul_eq_mul, mul_one] at h
  exact h.trans (Nat.add_le_add_right (sum_le_sum fun i _ => count_assigned q z (x i)
    (s i) (hx i)) _)

/-- Common missing directions give a bound for every number of terms. -/
theorem common_bound (x : I → Fin n → Fin m → Plane K) (y : Fin n → Fin m → Plane K)
    (t : J → Word n m) (A B : I → Matrix J (Label q n m) K)
    (h : ∀ j, ∃ w : Plane K, (∀ b, (∑ k, w k * y j b k) ≠ 0) ∧
      ∀ i, ∃ a, (∑ k, w k * x i j a k) = 0) :
    Fintype.card J ≤ Fintype.card I * (q * (m-1)^n) + cutRank (residual x y t A B) := by
  choose z hy hx using h
  simpa [budget] using assignment_bound x y t A B z (fun _ => univ) hy (fun i j _ => hx j i)

def mapped (x : Fin m → Plane K) (g : I → Fin n → Plane K ≃ₗ[K] Plane K) :
    I → Fin n → Fin m → Plane K := fun i j a => g i j (x a)

/-- All digits assigned to a single term each. The two label maps are unrestricted. -/
theorem projective_bound {x y : Fin m → Plane K} (hx : Configuration x)
    (hy : Configuration y) (hne : ¬ Equivalent x y)
    (g : I → Fin n → Plane K ≃ₗ[K] Plane K) (t : J → Word n m)
    (A B : I → Matrix J (Label q n m) K) (s : I → Finset (Fin n))
    (d : Fin n → I) (hd : ∀ i j, j ∈ s i → d j = i) :
    Fintype.card J ≤ (∑ i, q * budget m n (s i).card) +
      cutRank (residual (mapped x g) (fun _ => y) t A B) := by
  choose a ha using fun j => exists_outside hx hy hne (g (d j) j)
  apply assignment_bound _ _ _ _ _ (fun j => perp (g (d j) j (x (a j)))) _ ha
  intro i j h
  exact ⟨a j, by rw [hd i j h]; exact perp_self _⟩

theorem two_bound {x y : Fin m → Plane K} (hx : Configuration x)
    (hy : Configuration y) (hne : ¬ Equivalent x y)
    (g : Bool → Fin n → Plane K ≃ₗ[K] Plane K) (t : J → Word n m)
    (A B : Bool → Matrix J (Label q n m) K) (k : ℕ) (hk : k ≤ n) :
    Fintype.card J ≤ q * budget m n k + q * budget m n (n-k) +
      cutRank (residual (mapped x g) (fun _ => y) t A B) := by
  obtain ⟨s,_,hs⟩ := Finset.exists_subset_card_eq
    (show k ≤ (univ : Finset (Fin n)).card by simpa)
  let S : Bool → Finset (Fin n) := fun i => if i then s else sᶜ
  let d : Fin n → Bool := fun j => decide (j ∈ s)
  have hd : ∀ i j, j ∈ S i → d j = i := by
    intro i j
    cases i <;> simp [S, d]
  simpa [S, hs, Finset.card_compl] using projective_bound hx hy hne g t A B S d hd

theorem five_cost (q n : ℕ) (hn : 5 ≤ n) :
    q * budget 4 n 3 + q * budget 4 n (n-3) ≤ 1008 * q * 4^(n-5) := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hn
  simp only [budget, show 5 + u - 3 = 2 + u by omega,
    show 5 + u - (2 + u) = 3 by omega, show 5 + u - 5 = u by omega,
    show 4 - 1 = 3 by decide, pow_add]
  calc
    _ ≤ q * (3^3 * (4^2 * 4^u)) + q * (3^2 * 4^u * 4^3) := by
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)))) _
    _ = _ := by ring

theorem five_bound {x y : Fin 4 → Plane K} (hx : Configuration x)
    (hy : Configuration y) (hne : ¬ Equivalent x y) (hn : 5 ≤ n)
    (g : Bool → Fin n → Plane K ≃ₗ[K] Plane K) (t : J → Word n 4)
    (A B : Bool → Matrix J (Label q n 4) K) :
    Fintype.card J ≤ 1008 * q * 4^(n-5) +
      cutRank (residual (mapped x g) (fun _ => y) t A B) :=
  (two_bound hx hy hne g t A B 3 (by omega)).trans (Nat.add_le_add_right (five_cost q n hn) _)

theorem five_residual {x y : Fin 4 → Plane K} (hx : Configuration x)
    (hy : Configuration y) (hne : ¬ Equivalent x y) (hn : 5 ≤ n)
    (g : Bool → Fin n → Plane K ≃ₗ[K] Plane K)
    (A B : Bool → Matrix (Label q n 4) (Label q n 4) K) :
    16 * q * 4^(n-5) ≤ cutRank (residual (mapped x g) (fun _ => y) Prod.snd A B) := by
  have h := five_bound hx hy hne hn g Prod.snd A B
  simp only [Word, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] at h
  have he : q * 4^n = 1008 * q * 4^(n-5) + 16 * q * 4^(n-5) := by
    rw [show 4^n = 4^5 * 4^(n-5) by rw [← pow_add, Nat.add_sub_of_le hn]]
    ring
  exact Nat.le_of_add_le_add_left (he ▸ h : 1008 * q * 4^(n-5) + 16 * q * 4^(n-5) ≤ _)

theorem five_impossible {x y : Fin 4 → Plane K} (hx : Configuration x)
    (hy : Configuration y) (hne : ¬ Equivalent x y) (hn : 5 ≤ n) (hq : 0 < q)
    (g : Bool → Fin n → Plane K ≃ₗ[K] Plane K)
    (A B : Bool → Matrix (Label q n 4) (Label q n 4) K) :
    diagonal (copies q (fun _ : Fin n => y)) ≠
      ∑ i, image (copies q (mapped x g i)) (A i) (B i) := by
  intro he
  have hz : residual (mapped x g) (fun _ => y) Prod.snd A B = 0 := sub_eq_zero.mpr he
  have h := five_residual hx hy hne hn g A B
  rw [hz, cutRank_zero] at h
  exact (Nat.not_lt_of_ge h) (Nat.mul_pos (Nat.mul_pos (by decide) hq) (pow_pos (by decide) _))

theorem five_partial {x y : Fin 4 → Plane K} (hx : Configuration x)
    (hy : Configuration y) (hne : ¬ Equivalent x y)
    (g : Bool → Fin 5 → Plane K ≃ₗ[K] Plane K) (t : J → Word 5 4)
    (A B : Bool → Matrix J (Label 1 5 4) K)
    (he : diagonal (fun b => grid (fun _ => y) (t b)) =
      ∑ i, image (copies 1 (mapped x g i)) (A i) (B i)) :
    Fintype.card J ≤ 1008 := by
  have hz : residual (mapped x g) (fun _ => y) t A B = 0 := sub_eq_zero.mpr he
  simpa [hz] using five_bound hx hy hne (le_refl 5) g t A B

end
end ATG.Projective
