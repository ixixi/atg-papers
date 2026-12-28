module

public import ATG.A.Quantum

/-! Maximal independent sets of columns. Independence is expressed by
coordinate functionals, so the basis inverses are available as local maps. -/

@[expose] public section
noncomputable section
namespace ATG.A
open Finset

variable {E K : Type} [Fintype K] [DecidableEq E] {Z : Matrix K E ℂ}
    {B : Finset E} {L : Matrix E K ℂ}

def Reads (Z : Matrix K E ℂ) (B : Finset E) (L : Matrix E K ℂ) : Prop :=
  ∀ i ∈ B, ∀ j ∈ B, (L * Z) i j = delta i j

def ColumnBasis (Z : Matrix K E ℂ) (B : Finset E) : Prop :=
  (∃ L, Reads Z B L) ∧ ∀ D M, Reads Z D M → D.card ≤ B.card

theorem some_basis [Fintype E] (Z : Matrix K E ℂ) : ∃ B, ColumnBasis Z B := by
  classical
  let F := (univ : Finset (Finset E)).filter fun D => ∃ M, Reads Z D M
  have h : F.Nonempty := ⟨∅, by
    exact mem_filter.mpr ⟨mem_univ _, 0, by simp [Reads]⟩⟩
  obtain ⟨D, hD, hm⟩ := exists_max_image F card h
  exact ⟨D, (mem_filter.mp hD).2, fun D M hh => hm D (mem_filter.mpr ⟨mem_univ _, M, hh⟩)⟩

theorem add_column (h : Reads Z B L) {j : E} (hj : j ∉ B) (v : K → ℂ)
    (hv : ∀ a ∈ B, (∑ k, v k * Z k a) = 0)
    (hjv : (∑ k, v k * Z k j) ≠ 0) :
    ∃ M, Reads Z (insert j B) M := by
  let c := ∑ k, v k * Z k j
  let w := fun k => v k / c
  have hh (a : E) : (∑ k, w k * Z k a) = (∑ k, v k * Z k a) / c := by
    simp [w, div_mul_eq_mul_div, sum_div]
  have hw : (∑ k, w k * Z k j) = 1 := (hh j).trans (div_self hjv)
  have hw' (a) (ha : a ∈ B) : (∑ k, w k * Z k a) = 0 := by rw [hh, hv a ha, zero_div]
  refine ⟨Matrix.of fun i k => if i = j then w k else L i k - (L * Z) i j * w k, ?_⟩
  intro i hi a ha
  rcases mem_insert.mp hi with rfl|hi
  · rcases mem_insert.mp ha with rfl|ha
    · simpa [Matrix.mul_apply, delta] using hw
    · simpa [Matrix.mul_apply, delta, ne_of_mem_of_not_mem ha hj |>.symm] using hw' a ha
  · have hn := ne_of_mem_of_not_mem hi hj
    simp only [Matrix.mul_apply, Matrix.of_apply, hn, ↓reduceIte, sub_mul, sum_sub_distrib,
      mul_assoc, ← mul_sum]
    rcases mem_insert.mp ha with rfl|ha
    · rw [hw]
      simp [delta, hn]
    · rw [hw' _ ha, mul_zero, sub_zero]
      exact h _ hi _ ha

theorem pivot_basis (hb : ColumnBasis Z B) (h : Reads Z B L) {i j : E}
    (hi : i ∈ B) (hj : j ∉ B) (hp : (L * Z) i j ≠ 0) :
    ColumnBasis Z (insert j (B.erase i)) := by
  have hs := erase_subset i B
  refine ⟨add_column (L := L) (fun _ ha _ hx => h _ (hs ha) _ (hs hx))
    (fun hj' => hj (hs hj')) (L i) ?_ hp, ?_⟩
  · intro a ha
    have hn : i ≠ a := (mem_erase.mp ha).1.symm
    simpa [Matrix.mul_apply, delta, hn] using h _ hi a (hs ha)
  · intro D M hm
    rw [card_insert_of_notMem (fun hj' => hj (hs hj')), card_erase_add_one hi]
    exact hb.2 D M hm

theorem recover_columns (hb : ColumnBasis Z B) (h : Reads Z B L) (k : K) (j : E) :
    (∑ i ∈ B, Z k i * (L * Z) i j) = Z k j := by
  classical
  have hr (a) (ha : a ∈ B) : (∑ i ∈ B, Z k i * (L * Z) i a) = Z k a := by
    rw [sum_congr rfl (g := fun i => Z k i * delta i a) (fun i hi => by rw [h _ hi _ ha])]
    simp [delta, ha]
  by_contra hn
  have hj : j ∉ B := fun h' => hn (hr j h')
  let v := fun t => delta k t - ∑ i ∈ B, Z k i * L i t
  have hv (a) : (∑ t, v t * Z t a) = Z k a - ∑ i ∈ B, Z k i * (L * Z) i a := by
    simp only [v, sub_mul, sum_sub_distrib, sum_mul, mul_assoc]
    rw [sum_comm (s := univ) (t := B)]
    simp [delta, ite_mul, Matrix.mul_apply, mul_sum]
  obtain ⟨M,hM⟩ := add_column h hj v (fun a ha => by rw [hv, hr a ha, sub_self])
    (by rw [hv]; exact sub_ne_zero.mpr (Ne.symm hn))
  have hx := hb.2 _ _ hM
  rw [card_insert_of_notMem hj] at hx
  omega

end ATG.A
