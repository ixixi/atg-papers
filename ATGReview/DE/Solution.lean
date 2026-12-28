module

public import ATG.E.AllLabels
public import ATG.E.Multiplicity

/-! # A four-digit threshold for two-term tensor transformations

Choose two inequivalent sets of four points on a projective line.
Each word of length n selects n vectors. Put their tensor product on
the diagonal of a matrix, once for each copy of the word. Two terms
are available. In each, the two label maps may mix all copies and words,
but a map on one digit cannot mix it with another digit.

Can the sum give the full target diagonal at the same multiplicity?
Four digits work at every multiplicity from two on, and five or more
never work. We also compare the model in which a catalyst must be returned
unchanged. The one-copy case at four digits without a catalyst is open.
-/

@[expose] public section
namespace ATGReview.DE
open Matrix
noncomputable section

/-- Coordinates on the two-dimensional vector space over K. -/
abbrev Plane (K : Type*) := Bool → K

/-- A length-n word on four letters, with one letter per digit. -/
abbrev Word (n : ℕ) := Fin n → Fin 4

/-- A copy index and a word, used on each of the two label legs. -/
abbrev Label (d n : ℕ) := Fin d × Word n

/-- Coordinates of an n-fold tensor of plane vectors in the product basis. -/
abbrev Space (K : Type*) (n : ℕ) := (Fin n → Bool) → K

variable {K : Type*} [Field K] {n d q p : ℕ} {x y : Fin 4 → Plane K}

/-- Four nonzero vectors representing distinct projective points. -/
def Configuration (x : Fin 4 → Plane K) : Prop :=
  (∀ a, x a ≠ 0) ∧ ∀ a b (c : K), x a = c • x b → a = b

/-- An invertible linear map takes one set to the other up to relabeling and scaling. -/
def Equivalent (x y : Fin 4 → Plane K) : Prop :=
  ∃ (g : Plane K ≃ₗ[K] Plane K) (σ : Equiv.Perm (Fin 4)) (c : Fin 4 → K),
    (∀ a, c a ≠ 0) ∧ ∀ a, g (x a) = c a • y (σ a)

/-- Given a list of four vectors per digit, form the product selected by a word. -/
def wordTensor (v : Fin n → Fin 4 → Plane K) (a : Word n) : Space K n :=
  fun b => ∏ j, v j (a j) (b j)

/-- One term after applying the two label matrices to a diagonal list of tensors. -/
def term (v : Label q n → Space K n) (A B : Matrix (Label p n) (Label q n) K) :
    Matrix (Label p n) (Label p n) (Space K n) :=
  Matrix.of fun a b => ∑ l, (A a l * B b l) • v l

/-- Exact conversion from q copies of every source word to p copies of every
target word. The two terms are indexed by Bool. Each digit map may be singular. -/
def Ordinary (x y : Fin 4 → Plane K) (g : Bool → Fin n → Plane K →ₗ[K] Plane K)
    (A B : Bool → Matrix (Label p n) (Label q n) K) : Prop :=
  diagonal (fun l : Label p n => wordTensor (fun _ => y) l.2) =
    ∑ i, term (fun l => wordTensor (fun j => g i j ∘ x) l.2) (A i) (B i)

/-- A pair of invertible maps achieves a four-digit conversion if each term
can use its map on all four digits with some choice of label matrices. -/
def Achieves (x y : Fin 4 → Plane K) (g : Bool → Plane K ≃ₗ[K] Plane K) (q p : ℕ) : Prop :=
  ∃ A B : Bool → Matrix (Label p 4) (Label q 4) K,
    Ordinary x y (fun i _ => (g i).toLinearMap) A B

/-- Theorem 1.1(1), the gain in Theorem 9.1 and Corollary 9.3.
Choose the two maps before the multiplicities or the test. They achieve
all equal counts from two on and a strict gain at 34320 copies.
For every linear map M to matrices of any fixed shape, the sum of ranks
on the two source lists dominates 721/715 times the target sum.
This test counts each word once, even though the gain uses many copies. -/
theorem four_digits (hx : Configuration x) (hy : Configuration y) (hne : ¬ Equivalent x y) :
    ∃ g : Bool → Plane K ≃ₗ[K] Plane K,
      (∀ d : ℕ, 2 ≤ d → Achieves x y g d d) ∧
      Achieves x y g 34320 34608 ∧
      ∀ (u w : ℕ) (M : Space K 4 →ₗ[K] Matrix (Fin u) (Fin w) K),
        721 * (∑ a, (M (wordTensor (fun _ => y) a)).rank) ≤
          715 * (∑ i, ∑ a, (M (wordTensor (fun _ => g i ∘ x) a)).rank) := by
  refine ⟨ATG.Projective.align hx hy, ?_, ?_, ?_⟩
  · intro d hd
    exact ATG.Projective.all_exact hx hy hne hd
  · exact ATG.Projective.four_gain hx hy hne
  · intro u w M
    exact ATG.Projective.four_probe_bound hx hy hne M

/-- Contract each diagonal entry with z and multiply the catalyst slice
C by the resulting scalar. The label determines the diagonal block. -/
def slice {X : Type} [DecidableEq X] {u w : ℕ}
    (z : Space K n) (C : Matrix (Fin u) (Fin w) K) (v : X → Space K n) :
    Matrix (Fin u × X) (Fin w × X) K :=
  blockDiagonal fun a => (∑ b, z b * v a b) • C

/-- Equation (1) tested on all pairs of third-leg covectors.
R sends a catalyst covector to its matrix slice. The maps H act only on
these covectors. The two label maps can mix all catalyst and word labels.
The target has the original R. The lists v already include the digit maps. -/
def Returned {X Y : Type} [Fintype X] [DecidableEq X] [DecidableEq Y]
    {u w : ℕ} {Ω : Type*} [AddCommGroup Ω] [Module K Ω]
    (v : Bool → X → Space K n) (t : Y → Space K n)
    (R : Ω →ₗ[K] Matrix (Fin u) (Fin w) K) (H : Bool → Ω →ₗ[K] Ω)
    (A : Bool → Matrix (Fin u × Y) (Fin u × X) K)
    (B : Bool → Matrix (Fin w × Y) (Fin w × X) K) : Prop :=
  ∀ z ω, slice z (R ω) t =
    ∑ i, A i * slice z (R (H i ω)) (v i) * (B i)ᵀ

/-- The shared index of dimension d has scalar third leg and slice a times the identity. -/
def shared (K : Type*) [Field K] (d : ℕ) : K →ₗ[K] Matrix (Fin d) (Fin d) K where
  toFun a := a • 1
  map_add' _ _ := add_smul ..
  map_smul' _ _ := mul_smul ..

/-- The identification in Theorem 1.1(1) works for any positive length
and any lists x and y. With identity action on the scalar leg, returning
this nonzero index at one copy is equivalent to ordinary conversion at d
copies, keeping the same matrices and digit maps in both directions. -/
theorem shared_index (x y : Fin 4 → Plane K) (_hn : 0 < n) (hd : 0 < d)
    (g : Bool → Fin n → Plane K →ₗ[K] Plane K)
    (A B : Bool → Matrix (Label d n) (Label d n) K) :
    shared K d ≠ 0 ∧
      (Returned (fun i => wordTensor (fun j => g i j ∘ x))
        (wordTensor (fun _ => y)) (shared K d) (fun _ => LinearMap.id) A B ↔
        Ordinary x y g A B) := by
  refine ⟨ATG.Projective.shared_nonzero hd, ?_⟩
  have h := ATG.Projective.shared_iff (fun i => wordTensor (fun j => g i j ∘ x))
    (wordTensor (fun _ => y)) A B
  exact ⟨fun e => h.mp (fun z a => sub_eq_zero.mpr (e z a)),
    fun e z a => sub_eq_zero.mp (h.mpr e z a)⟩

/-- Necessary conditions on input q and output p. A singular map in
either term gives the first bound. At length at least four, every split
of the digits between the two terms gives a bound, even for singular maps.
The last two inequalities single out the threshold. -/
def Bounds (g : Bool → Fin n → Plane K →ₗ[K] Plane K) (q p : ℕ) : Prop :=
  (∀ i j, ¬ Function.Bijective (g i j) → 4^(n-2) * p ≤ 3^(n-2) * q) ∧
  (4 ≤ n → ∀ k ≤ n, p * 4^n ≤ q * (3^k * 4^(n-k) + 3^(n-k) * 4^k)) ∧
  (n = 4 → 8 * p ≤ 9 * q) ∧ (5 ≤ n → 64 * p ≤ 63 * q)

private theorem collect_bounds (g : Bool → Fin n → Plane K →ₗ[K] Plane K) (q p : ℕ)
    (hs : ∀ i j, ¬ Function.Bijective (g i j) → 4^(n-2) * p ≤ 3^(n-2) * q)
    (hb : 4 ≤ n → ∀ k ≤ n, p * 4^n ≤
      q * ATG.Projective.budget 4 n k + q * ATG.Projective.budget 4 n (n-k)) :
    Bounds g q p := by
  refine ⟨hs, ?_, ?_, ?_⟩
  · intro h4 k hk
    have h := hb h4 k hk
    simp only [ATG.Projective.budget, Nat.sub_sub_self hk] at h
    rw [Nat.mul_add]
    exact h
  · intro h4
    subst n
    exact ATG.Projective.four_rate (hb le_rfl)
  · intro h5
    exact ATG.Projective.five_rate h5 (hb (by omega))

/-- Theorems 1.1(2) and 1.2(2–3) without a catalyst.
For full word lists these bounds hold for all label matrices.
In particular no positive equal multiplicities work at length five or more. -/
theorem ordinary_bounds (hx : Configuration x) (hy : Configuration y) (hne : ¬ Equivalent x y)
    (hn : 2 ≤ n) (_hq : 0 < q) (_hp : 0 < p)
    (g : Bool → Fin n → Plane K →ₗ[K] Plane K)
    (A B : Bool → Matrix (Label p n) (Label q n) K)
    (h : Ordinary x y g A B) : Bounds g q p := by
  refine collect_bounds g q p ?_ ?_
  · intro i j hs
    exact ATG.Projective.singular_exact_rate hx hy hne hn g i j hs A B h
  · intro h4
    exact ATG.Projective.exact_split hx hy hne h4 g A B h

/-- The same bounds when an arbitrary nonzero finite catalyst is returned
exactly. Its third leg has dimension r and acts separately from the digits. -/
theorem catalyst_bounds {u w r : ℕ}
    (hx : Configuration x) (hy : Configuration y) (hne : ¬ Equivalent x y)
    (hn : 2 ≤ n) (_hq : 0 < q) (_hp : 0 < p)
    (g : Bool → Fin n → Plane K →ₗ[K] Plane K)
    (R : (Fin r → K) →ₗ[K] Matrix (Fin u) (Fin w) K) (hR : R ≠ 0)
    (H : Bool → (Fin r → K) →ₗ[K] (Fin r → K))
    (A : Bool → Matrix (Fin u × Label p n) (Fin u × Label q n) K)
    (B : Bool → Matrix (Fin w × Label p n) (Fin w × Label q n) K)
    (h : Returned (fun i l => wordTensor (fun j => g i j ∘ x) l.2)
      (fun l => wordTensor (fun _ => y) l.2) R H A B) : Bounds g q p := by
  have he : ATG.Projective.Returns
      (fun i => ATG.Projective.copies q (ATG.Projective.linearGrid x g i))
      (ATG.Projective.copies p (fun _ => y)) R H A B :=
    fun z ω => sub_eq_zero.mpr (h z ω)
  refine collect_bounds g q p ?_ ?_
  · intro i j hs
    exact ATG.Projective.singular_return_rate hx hy hne hn g i j hs hR H A B he
  · intro h4
    exact ATG.Projective.return_split hx hy hne h4 g hR H A B he

end
end ATGReview.DE
