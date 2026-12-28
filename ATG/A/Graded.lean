module

public import ATG.A.Flag
public import ATG.A.Copying

/-! Passing to the associated graded list by a minimal weight slice.
All unused rows and labels are padded with zeros. -/

@[expose] public section
noncomputable section
namespace ATG.A
open Finset

variable {E K : Type} [Fintype E] [DecidableEq E] [Fintype K] {Z : Matrix K E ℂ}
    {B : Finset E} {L : Matrix E K ℂ} {p : Finset E → ℝ} {b : ℝ} {f : Evaluation}

def coords (B : Finset E) (L : Matrix E K ℂ) (Z : Matrix K E ℂ) : Matrix E E ℂ :=
  Matrix.of fun i j => if i ∈ B then (L * Z) i j else 0

def graded (u : E → ℝ) (W : Matrix E E ℂ) (S : Finset ℝ) : Matrix E E ℂ :=
  Matrix.of fun i j => if u i = u j ∧ u j ∈ S then W i j else 0

theorem coords_value (hm : MonotoneLocal f) (hb : ColumnBasis Z B) (h : Reads Z B L) :
    f (listTensor (coords B L Z)) = f (listTensor Z) := by
  let M := fun i k => if i ∈ B then L i k else 0
  have hh : localImage delta delta M (listTensor Z) = listTensor (coords B L Z) := by
    funext i j a
    by_cases he : i = j <;> by_cases ha : a ∈ B <;>
      simp [listTensor, localImage, delta, M, he, ha, coords, Matrix.mul_apply, ite_mul]
  have hg : localImage delta delta Z (listTensor (coords B L Z)) = listTensor Z := by
    funext i j a
    by_cases he : i = j <;>
      simp [listTensor, localImage, delta, he, coords, ite_mul,
        recover_columns hb h]
  rw [← hh]
  exact le_antisymm (hm _ _ _ _) (hh.symm ▸ hg ▸ hm delta delta Z (listTensor (coords B L Z)))

theorem coords_support (hp : OptimalMix Z b p) (hb : 0 < b) (hb' : b < 1)
    (hB : 0 < p B) (h : Reads Z B L) {i j}
    (hn : coords B L Z i j ≠ 0) : i ∈ B ∧ 0 < loadAt p i ∧ loadAt p i ≤ loadAt p j := by
  by_cases hi : i ∈ B
  · exact ⟨hi,positive_load hp.1 hB hi,triangular hp hb hb' hB h hi (by simpa [coords,hi] using hn)⟩
  simp [coords,hi] at hn

theorem read_level (hp : OptimalMix Z b p) (hb : 0 < b) (hb' : b < 1)
    (hB : 0 < p B) (h : Reads Z B L) {D : Finset E} (hD : 0 < p D)
    {M : Matrix E K ℂ} (hm : Reads Z D M) (t : ℝ) :
    Reads (graded (loadAt p) (coords B L Z) {t}) (D ∩ levelSet p t) (M * Z) := by
  intro i hi j hj
  obtain ⟨hi',hit⟩ := mem_inter.mp hi
  obtain ⟨hj',hjt⟩ := mem_inter.mp hj
  have hi'' := (mem_filter.mp hit).2
  have hj'' := (mem_filter.mp hjt).2
  rw [← hm _ hi' _ hj', ← coeff_recovery (hp.1.2.2 _ hB) h M i j,
    ← Fintype.sum_extend_by_zero B (fun a => (M * Z) i a * (L * Z) a j), Matrix.mul_apply]
  apply sum_congr rfl
  intro a _
  by_cases ha : a ∈ B
  · by_cases h₁ : (M * Z) i a = 0
    · simp [h₁]
    by_cases h₂ : (L * Z) a j = 0
    · simp [graded,coords,h₂]
    have h₃ := triangular hp hb hb' hB h ha h₂
    have h₄ := triangular hp hb hb' hD hm hi' h₁
    have ht : loadAt p a = t := by linarith
    simp [graded,coords,ha,ht,hj'']
  simp [graded,coords,ha]

theorem grade_bound (hb' : b < 1) (hf : Weighted b f)
    {u : E → ℝ} {W : Matrix E E ℂ} (hw : ∀ i j, W i j ≠ 0 → u i ≤ u j) :
    f (listTensor (graded u W (univ.image u))) ≤ f (listTensor W) := by
  let r := fun i => (univ.filter fun j => u j < u i).card
  have hr (i) : r i ≤ Fintype.card E := card_le_univ _
  have hr' (i j) (h : u i < u j) : r i < r j := by
    apply card_lt_card
    exact ⟨fun _ hk => mem_filter.mpr ⟨mem_univ _, ((mem_filter.mp hk).2).trans h⟩,
      fun hn => lt_irrefl _ ((mem_filter.mp (hn (mem_filter.mpr ⟨mem_univ i,h⟩))).2)⟩
  let s := fun i => Fintype.card E - r i
  have he : listTensor (graded u W (univ.image u)) =
      slice r (fun _ => 0) s (Fintype.card E) (listTensor W) := by
    funext i j k
    by_cases hh : u k = u i
    · have hh' : r k = r i := by simp [r,hh]
      simp [slice,graded,s,hh,hh',listTensor,Nat.add_sub_of_le (hr i)]
    have hn : r k ≠ r i := (lt_or_gt_of_ne hh).elim (fun h => (hr' _ _ h).ne)
      (fun h => (hr' _ _ h).ne')
    have hl : r i + (Fintype.card E - r k) ≠ Fintype.card E := by have := hr k;omega
    simp [slice,graded,hh,listTensor,s,hl]
  rw [he]
  apply minimum_slice hb' hf
  intro i j k hn
  have ht : W k i ≠ 0 := by intro h; simp [listTensor,h] at hn
  have hrle : r k ≤ r i := by
    apply card_le_card
    intro a ha
    exact mem_filter.mpr ⟨mem_univ _, ((mem_filter.mp ha).2).trans_le (hw _ _ ht)⟩
  unfold s
  omega

def splitLeg (u : E → ℝ) (S : Finset ℝ) : E ⊕ E → E → ℂ
  | .inl i, x => if u i ∈ S then delta i x else 0
  | .inr i, x => if u i ∉ S then delta i x else 0

theorem grade_add (hm : MonotoneLocal f) (ha : AdditiveBlocks f)
    (u : E → ℝ) (W : Matrix E E ℂ) (S : Finset ℝ) (t : ℝ) (ht : t ∉ S) :
    f (listTensor (graded u W {t})) + f (listTensor (graded u W S)) ≤
      f (listTensor (graded u W (insert t S))) := by
  let A := splitLeg u {t}
  have he : localImage A A A (listTensor (graded u W (insert t S))) =
      blockSum (listTensor (graded u W {t})) (listTensor (graded u W S)) := by
    funext i j k
    rcases i with i|i <;> rcases j with j|j <;> rcases k with k|k <;>
      simp [localImage,blockSum,A,splitLeg,delta,ite_mul,mul_ite,sum_ite_irrel,listTensor] <;> simp [graded] <;>
      grind
  have hadd : f (blockSum (listTensor (graded u W {t})) (listTensor (graded u W S))) =
    f (listTensor (graded u W {t})) + f (listTensor (graded u W S)) := ha _ _
  rw [← hadd, ← he]
  exact hm _ _ _ _

theorem total_grade (hb' : b < 1) (hf : Weighted b f)
    {u : E → ℝ} {W : Matrix E E ℂ} (hw : ∀ i j, W i j ≠ 0 → u i ≤ u j) :
    ∑ t ∈ univ.image u, f (listTensor (graded u W {t})) ≤ f (listTensor W) := by
  apply le_trans _ (grade_bound hb' hf hw)
  generalize univ.image u = S
  induction S using Finset.induction_on with
  | empty => rw [sum_empty]; exact weighted_nonneg hb' hf _
  | @insert t S ht ih =>
    rw [sum_insert ht]
    exact (add_le_add le_rfl ih).trans (grade_add hf.1 hf.2.1 u W S t ht)

end ATG.A
