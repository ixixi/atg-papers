module

public import ATG.A.Principal
public import Mathlib.LinearAlgebra.Matrix.Rank

/-! Saturated prefixes, principal rank increments and block prices.
Zero columns are allowed, including the all-zero list. -/

@[expose] public section
noncomputable section
namespace ATG.A
open Finset

variable {E K : Type} [Fintype E] [DecidableEq E] [Fintype K] {Z : Matrix K E ℂ}
    {B : Finset E} {L : Matrix E K ℂ} {p : Finset E → ℝ} {b : ℝ}

def colRank (Z : Matrix K E ℂ) (S : Finset E) : ℕ :=
  (Z.submatrix id (Subtype.val : S → E)).rank

def levelSet (p : Finset E → ℝ) (t : ℝ) := univ.filter fun i => loadAt p i = t

def belowSet (p : Finset E → ℝ) (t : ℝ) := univ.filter fun i => loadAt p i < t

def throughSet (p : Finset E → ℝ) (t : ℝ) := univ.filter fun i => loadAt p i ≤ t

def levelRank (Z : Matrix K E ℂ) (p : Finset E → ℝ) (t : ℝ) :=
  colRank Z (throughSet p t) - colRank Z (belowSet p t)

omit [Fintype E] in
theorem coeff_recovery (hb : ColumnBasis Z B) (h : Reads Z B L)
    (M : Matrix E K ℂ) (i j : E) :
    ∑ a ∈ B, (M * Z) i a * (L * Z) a j = (M * Z) i j := by
  change ∑ a ∈ B, (∑ k, M i k * Z k a) * (L * Z) a j = ∑ k, M i k * Z k j
  simp only [sum_mul, mul_assoc]
  rw [sum_comm]
  simp only [← mul_sum, recover_columns hb h]

omit [Fintype E] in
theorem rank_lower (S : Finset E) (h : Reads Z B L) : (B ∩ S).card ≤ colRank Z S := by
  let D := B ∩ S
  let X := Z.submatrix id (Subtype.val : S → E)
  let R : Matrix S D ℂ := Matrix.of fun a j => delta a.val j.val
  let M := L.submatrix (Subtype.val : D → E) id
  have he : M * (X * R) = 1 := by
    rw [← Matrix.mul_assoc]
    ext i j
    have hj := (mem_inter.mp j.property).2
    change ∑ a : S, (M * X) i a * delta a.val j.val = _
    rw [show (∑ a : S, (M * X) i a * delta a.val j.val) = (M * X) i ⟨j.val,hj⟩ by
      rw [sum_eq_single (⟨j.val,hj⟩ : S)]
      · simp [delta]
      · intro a _ ha
        have hn : a.val ≠ j.val := fun he => ha (Subtype.ext he)
        simp [delta,hn]
      · simp]
    change (L * Z) i.val j.val = _
    rw [h _ (mem_inter.mp i.property).1 _ (mem_inter.mp j.property).1]
    simp only [delta, Matrix.one_apply, Subtype.ext_iff]
  have hn := (Matrix.rank_mul_le_right M (X * R)).trans (Matrix.rank_mul_le_left X R)
  rw [he, Matrix.rank_one, Fintype.card_coe] at hn
  exact hn

theorem saturated (hp : OptimalMix Z b p) (hb : 0 < b) (hb' : b < 1)
    (hB : 0 < p B) {S : Finset E} (hs : ∀ i j, loadAt p i ≤ loadAt p j → j ∈ S → i ∈ S) :
    (B ∩ S).card = colRank Z S := by
  have hbase := hp.1.2.2 B hB
  obtain ⟨L,h⟩ := hbase.1
  let X := Z.submatrix id (Subtype.val : ↥(B ∩ S) → E)
  let W := (L * Z).submatrix (Subtype.val : ↥(B ∩ S) → E) (Subtype.val : S → E)
  have he : X * W = Z.submatrix id (Subtype.val : S → E) := by
    ext k j
    change (∑ a : ↥(B ∩ S), Z k a.val * (L * Z) a.val j.val) = Z k j.val
    rw [← sum_subtype (B ∩ S) (fun _ => Iff.rfl)
      (fun a => Z k a * (L * Z) a j.val), ← recover_columns hbase h k j.val]
    refine sum_subset inter_subset_left (fun i hi hn => ?_)
    have hz : (L * Z) i j.val = 0 := by
      by_contra hu
      exact hn (mem_inter.mpr ⟨hi, hs i _ (triangular hp hb hb' hB h hi hu) j.property⟩)
    rw [hz, mul_zero]
  have hn := (Matrix.rank_mul_le_left X W).trans (Matrix.rank_le_card_width X)
  rw [he, Fintype.card_coe] at hn
  exact le_antisymm (rank_lower S h) hn

theorem prefix_load (hp : OptimalMix Z b p) (hb : 0 < b) (hb' : b < 1)
    (S : Finset E) :
    (∑ i ∈ S, loadAt p i) ≤ colRank Z S ∧
      ((∀ i j, loadAt p i ≤ loadAt p j → j ∈ S → i ∈ S) →
        ∑ i ∈ S, loadAt p i = (colRank Z S : ℝ)) := by
  have he : ∑ i ∈ S, loadAt p i = ∑ D, p D * ((D ∩ S).card : ℝ) := by
    unfold loadAt
    rw [sum_comm]
    apply sum_congr rfl
    intro D _
    rw [← sum_filter, show S.filter (· ∈ D) = D ∩ S by ext; simp [and_comm],
      sum_const, nsmul_eq_mul, mul_comm]
  have ht : ∑ D, p D * (colRank Z S : ℝ) = (colRank Z S : ℝ) := by
    rw [← sum_mul, hp.1.2.1, one_mul]
  rw [he, ← ht]
  constructor
  · apply sum_le_sum
    intro D _
    rcases (hp.1.1 D).eq_or_lt with hz|hd
    · rw [← hz,zero_mul,zero_mul]
    obtain ⟨L,h⟩ := (hp.1.2.2 D hd).1
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast rank_lower S h) hd.le
  · intro hs
    apply sum_congr rfl
    intro D _
    rcases (hp.1.1 D).eq_or_lt with hz|hd
    · rw [← hz,zero_mul,zero_mul]
    rw [saturated hp hb hb' hd hs]

theorem level_size (hp : OptimalMix Z b p) (hb : 0 < b) (hb' : b < 1) (t : ℝ) :
    (levelRank Z p t : ℝ) = (levelSet p t).card * t ∧
      ∀ B, 0 < p B → (B ∩ levelSet p t).card = levelRank Z p t := by
  have hs : ∀ i j, loadAt p i ≤ loadAt p j → j ∈ throughSet p t → i ∈ throughSet p t := by
    simp [throughSet]; exact fun _ _ h h' => h.trans h'
  have hl : ∀ i j, loadAt p i ≤ loadAt p j → j ∈ belowSet p t → i ∈ belowSet p t := by
    simp [belowSet]; exact fun _ _ h h' => h.trans_lt h'
  have he : throughSet p t = belowSet p t ∪ levelSet p t := by
    ext; simp [throughSet,belowSet,levelSet,le_iff_lt_or_eq]
  have hd : Disjoint (belowSet p t) (levelSet p t) := by
    simp [disjoint_left,belowSet,levelSet]; exact fun _ h => h.ne
  have eq (D) (hD : 0 < p D) : colRank Z (throughSet p t) =
      colRank Z (belowSet p t) + (D ∩ levelSet p t).card := by
    rw [← saturated hp hb hb' hD hs, ← saturated hp hb hb' hD hl, he,
      inter_union_distrib_left, card_union_of_disjoint
        (Disjoint.mono inter_subset_right inter_subset_right hd)]
  obtain ⟨D,hD⟩ := active_basis hp.1
  constructor
  · have h₁ := (prefix_load hp hb hb' _).2 hs
    have h₂ := (prefix_load hp hb hb' _).2 hl
    have ht : ∑ i ∈ levelSet p t, loadAt p i = (levelSet p t).card * t := by
      rw [sum_congr (rfl : levelSet p t = _) (f := loadAt p) (g := fun _ => t) (fun i hi => (mem_filter.mp hi).2),
        sum_const, nsmul_eq_mul]
    rw [levelRank,Nat.cast_sub (by rw [eq D hD]; omega),← h₁,← h₂,
      he,sum_union hd,ht]
    ring
  · intro D h
    rw [levelRank,eq D h, Nat.add_sub_cancel_left]

theorem principal_value (hp : OptimalMix Z b p) (hb : 0 < b) (hb' : b < 1) :
    objective b (loadAt p) = ∑ t ∈ univ.image (loadAt p),
      ((levelSet p t).card : ℝ) ^ (1-b) * (levelRank Z p t : ℝ) ^ b := by
  symm
  apply sum_image' (fun i => loadAt p i ^ b)
  intro i hi
  have hn : 0 < (levelSet p (loadAt p i)).card := card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,rfl⟩⟩
  have hnr : 0 < ((levelSet p (loadAt p i)).card : ℝ) := by exact_mod_cast hn
  rw [(level_size hp hb hb' _).1, Real.mul_rpow hnr.le (load_nonneg hp.1 _),
    ← mul_assoc, ← Real.rpow_add hnr, sub_add_cancel, Real.rpow_one]
  rw [← nsmul_eq_mul, ← sum_const]
  exact sum_congr rfl (fun k hk => by rw [(mem_filter.mp hk).2])

end ATG.A
