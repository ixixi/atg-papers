module

public import ATG.A.Flag
public import ATG.A.Weighted

/-! Passing to the associated graded list by a single diagonal scaling.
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

theorem grade_bound (hc : SpectralClosure) (hb' : b < 1) (hf : Weighted b f)
    {u : E → ℝ} {W : Matrix E E ℂ} (hw : ∀ i j, W i j ≠ 0 → u i ≤ u j) :
    f (listTensor (graded u W (univ.image u))) ≤ f (listTensor W) := by
  let F := fun z : ℂ => listTensor (Matrix.of fun i j =>
    ((‖z‖ ^ (u j - u i) : ℝ) : ℂ) * W i j)
  have hz : F 0 = listTensor (graded u W (univ.image u)) := by
    funext i j k
    by_cases he : u k = u i
    · simp [F,graded,listTensor,he]
    · simp [F,graded,listTensor,he,Real.zero_rpow (sub_ne_zero.mpr (Ne.symm he))]
  rw [← hz]
  apply hc f hf.1 hf.2.1 hf.2.2.1 (weighted_zero hb' hf) (fun _ hx => weighted_pos hf hx)
    (weighted_diag hb' hf) F _ (weighted_nonneg hb' hf _)
  · apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    apply continuous_pi
    intro k
    by_cases he : i = j
    · by_cases hh : W k i = 0
      · simp [F,listTensor,hh]; exact continuous_const
      have hcont : Continuous (fun z : ℂ => ‖z‖ ^ (u i - u k)) :=
        continuous_norm.rpow_const (fun _ => Or.inr (sub_nonneg.mpr (hw _ _ hh)))
      simp only [F,listTensor,he.symm,↓reduceIte,Matrix.of_apply]
      fun_prop
    simp [F,listTensor,he]; exact continuous_const
  · intro z hz'
    let a := fun i x => ((‖z‖ ^ u i : ℝ) : ℂ) * delta i x
    let c := fun k x => ((‖z‖ ^ (- u k) : ℝ) : ℂ) * delta k x
    have he : F z = localImage a delta c (listTensor W) := by
      funext i j k
      by_cases hij : i = j <;>
        simp [F,a,c,localImage,listTensor,delta,hij,mul_ite,ite_mul,sub_eq_add_neg,
          Real.rpow_add (norm_pos_iff.mpr hz'),mul_assoc]
    rw [he]
    exact hf.1 _ _ _ _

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

theorem total_grade (hc : SpectralClosure) (hb' : b < 1) (hf : Weighted b f)
    {u : E → ℝ} {W : Matrix E E ℂ} (hw : ∀ i j, W i j ≠ 0 → u i ≤ u j) :
    ∑ t ∈ univ.image u, f (listTensor (graded u W {t})) ≤ f (listTensor W) := by
  apply le_trans _ (grade_bound hc hb' hf hw)
  generalize univ.image u = S
  induction S using Finset.induction_on with
  | empty => rw [sum_empty]; exact weighted_nonneg hb' hf _
  | @insert t S ht ih =>
    rw [sum_insert ht]
    exact (add_le_add le_rfl ih).trans (grade_add hf.1 hf.2.1 u W S t ht)

end ATG.A
