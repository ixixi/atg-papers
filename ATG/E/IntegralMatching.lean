module

public import ATG.E.LossFlow
public import Mathlib.Combinatorics.Hall.Finite

/-! Rounding fractional allocations to exact integral margins via Hall's theorem. -/

@[expose] public section

namespace ATG.Projective
open Finset
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J]
  {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

abbrev UnitsOf (c : Stock I) := Σ i, Fin (c i)

theorem units_count (c : Stock I) (s : Finset I) [DecidableEq I] :
    (univ.filter (fun a : UnitsOf c => a.1 ∈ s)).card = ∑ i ∈ s, c i := by
  rw [card_eq_sum_ones, sum_filter,Fintype.sum_sigma]
  have he : univ.filter (fun i => i ∈ s) = s := by ext; simp
  conv_rhs => rw [← he,sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases hi : i ∈ s <;> simp [hi]

theorem match_units (c : Stock I) (d : Stock J) (R : I → J → Prop)
    (f : I → J → F) (hn : ∀ i j, 0 ≤ f i j) (hr : ∀ i j, ¬R i j → f i j = 0)
    (hs : ∀ i, (∑ j, f i j) = c i) (ht : ∀ j, (∑ i, f i j) = d j) :
    ∃ e : UnitsOf c ≃ UnitsOf d, ∀ a, R a.1 (e a).1 := by
  classical
  let nbr := fun a : UnitsOf c => univ.filter (fun b : UnitsOf d => R a.1 b.1)
  have h (S : Finset (UnitsOf c)) : S.card ≤ (S.biUnion nbr).card := by
    let U := S.image Sigma.fst
    let V := univ.filter (fun j => ∃ i ∈ U, R i j)
    have h₁ : S.card ≤ ∑ i ∈ U, c i := by
      rw [← units_count]
      exact card_le_card fun a ha => mem_filter.mpr ⟨mem_univ _,mem_image_of_mem _ ha⟩
    have h₂ : (∑ i ∈ U, c i) ≤ ∑ j ∈ V, d j := by
      apply Nat.cast_le (α := F) |>.mp
      rw [Nat.cast_sum,Nat.cast_sum]
      calc
        _ = ∑ i ∈ U, ∑ j ∈ V, f i j := by
          apply sum_congr rfl
          intro i hi
          rw [← hs i]
          exact (sum_subset (subset_univ V) fun j _ hj =>
            hr i j fun h => hj (mem_filter.mpr ⟨mem_univ _,i,hi,h⟩)).symm
        _ = ∑ j ∈ V, ∑ i ∈ U, f i j := sum_comm
        _ ≤ _ := sum_le_sum fun j _ => by
          rw [← ht j]
          exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => hn i j
    apply (h₁.trans h₂).trans
    rw [← units_count]
    apply card_le_card
    intro b hb
    obtain ⟨i,hi,hb⟩ := (mem_filter.mp (show b.1 ∈ univ.filter (fun j => ∃ i ∈ U, R i j) from (mem_filter.mp hb).2)).2
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
    exact mem_biUnion.mpr ⟨a,ha,mem_filter.mpr ⟨mem_univ _,hb⟩⟩
  obtain ⟨g,hg,ha⟩ := (all_card_le_biUnion_card_iff_existsInjective' nbr).mp h
  have he : Fintype.card (UnitsOf c) = Fintype.card (UnitsOf d) := by
    simp only [UnitsOf,Fintype.card_sigma,Fintype.card_fin]
    apply Nat.cast_injective (R := F)
    rw [Nat.cast_sum,Nat.cast_sum]
    simp_rw [← hs,← ht]
    exact sum_comm
  exact ⟨Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hg,he⟩),
    fun a => (mem_filter.mp (ha a)).2⟩

theorem integral_allocation (c : Stock I) (d : Stock J) (R : I → J → Prop)
    (f : I → J → F) (hn : ∀ i j, 0 ≤ f i j) (hr : ∀ i j, ¬R i j → f i j = 0)
    (hs : ∀ i, (∑ j, f i j) = c i) (ht : ∀ j, (∑ i, f i j) = d j) :
    ∃ g : I → J → ℕ, (∀ i j, ¬R i j → g i j = 0) ∧
      (∀ i, (∑ j, g i j) = c i) ∧ ∀ j, (∑ i, g i j) = d j := by
  classical
  obtain ⟨e,he⟩ := match_units c d R f hn hr hs ht
  let g := fun i j => ∑ a : Fin (c i), if (e ⟨i,a⟩).1 = j then 1 else 0
  refine ⟨g,fun i j hij => ?_,fun i => ?_,fun j => ?_⟩
  · apply sum_eq_zero
    intro a _
    have h : (e ⟨i,a⟩).1 ≠ j := fun h => hij (h ▸ he ⟨i,a⟩)
    simp [h]
  · unfold g
    rw [sum_comm]
    simp
  · change (∑ i, ∑ a : Fin (c i), (fun b : UnitsOf d =>
      if b.1 = j then 1 else 0) (e ⟨i,a⟩)) = _
    rw [← Fintype.sum_sigma (fun x : UnitsOf c => if (e x).1 = j then 1 else 0)]
    rw [Equiv.sum_comp e (fun b : UnitsOf d => if b.1 = j then 1 else 0)]
    simpa using units_count d {j}

end
end ATG.Projective
