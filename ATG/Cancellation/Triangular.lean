module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Preorder.Finite
public import Mathlib.Data.Fintype.Pi

/-! Triangular inversion for finite multisets of test profiles. -/

@[expose] public section

namespace ATG.Cancellation

open scoped Classical

open Finset

/-- The test indexed by a column is positive there and can only detect
columns dominating it. Hence equal test totals give equal multiplicities. -/
theorem profile_counts {D A : Type} [Fintype A] (k : D → D → ℕ) (x y : A → D)
    (hx : ∀ i, 0 < k (x i) (x i)) (hy : ∀ i, 0 < k (y i) (y i))
    (hmono : ∀ p q, 0 < k p q → ∀ r, k r p ≤ k r q)
    (hs : ∀ p, ∑ i, k p (x i) = ∑ i, k p (y i)) (c : D → ℕ) :
    (univ.filter fun i ↦ (fun p ↦ k p (x i)) = c).card =
      (univ.filter fun i ↦ (fun p ↦ k p (y i)) = c).card := by
  classical
  let col : D → D → ℕ := fun q p ↦ k p q
  let s : Finset (D → ℕ) := univ.image (col ∘ x) ∪ univ.image (col ∘ y)
  let n (z : A → D) (c : D → ℕ) := (univ.filter fun i ↦ col (z i) = c).card
  have inX (i : A) : col (x i) ∈ s :=
    mem_union_left _ (mem_image_of_mem (col ∘ x) (mem_univ i))
  have inY (i : A) : col (y i) ∈ s :=
    mem_union_right _ (mem_image_of_mem (col ∘ y) (mem_univ i))
  have total (z : A → D) (hz : ∀ i, col (z i) ∈ s) (p : D) :
      ∑ c ∈ s, n z c * c p = ∑ i, k p (z i) := by
    have h := sum_fiberwise_of_maps_to' (s := univ) (t := s)
      (g := fun i ↦ col (z i)) (fun i _ ↦ hz i) (fun c ↦ c p)
    simpa only [sum_const, Nat.nsmul_eq_mul, n, col] using h
  have witness (c : D → ℕ) (hc : c ∈ s) : ∃ p, col p = c ∧ 0 < c p := by
    rcases mem_union.mp hc with h | h
    · obtain ⟨i, _, rfl⟩ := mem_image.mp h
      exact ⟨x i, rfl, hx i⟩
    · obtain ⟨i, _, rfl⟩ := mem_image.mp h
      exact ⟨y i, rfl, hy i⟩
  have counts (c : D → ℕ) (hc : c ∈ s) : n x c = n y c := by
    by_contra hne
    let t := {d ∈ s | n x d ≠ n y d}
    obtain ⟨v, hv, hmax⟩ := Finset.exists_maximal (s := t) ⟨c, mem_filter.mpr ⟨hc, hne⟩⟩
    obtain ⟨hvs, hvn⟩ := mem_filter.mp hv
    obtain ⟨p, rfl, hp⟩ := witness v hvs
    have other : ∑ d ∈ s.erase (col p), n x d * d p =
        ∑ d ∈ s.erase (col p), n y d * d p := by
      apply sum_congr rfl
      intro d hd
      obtain ⟨hne', hds⟩ := mem_erase.mp hd
      by_cases he : n x d = n y d
      · rw [he]
      by_cases hd0 : d p = 0
      · simp [hd0]
      obtain ⟨q, rfl, _⟩ := witness d hds
      have hle : col p ≤ col q := hmono p q (Nat.pos_of_ne_zero hd0)
      exact (hne' (le_antisymm (hmax (mem_filter.mpr ⟨hds, he⟩) hle) hle)).elim
    have sum_eq := (total x inX p).trans ((hs p).trans (total y inY p).symm)
    rw [← sum_erase_add _ _ hvs, ← sum_erase_add s (fun c ↦ n y c * c p) hvs,
      other] at sum_eq
    exact hvn (Nat.eq_of_mul_eq_mul_right hp (add_left_cancel sum_eq))
  by_cases hc : c ∈ s
  · exact counts c hc
  · have hx' (i : A) : col (x i) ≠ c := fun he => hc (he ▸ inX i)
    have hy' (i : A) : col (y i) ≠ c := fun he => hc (he ▸ inY i)
    change n x c = n y c
    simp [n, hx', hy']

end ATG.Cancellation
