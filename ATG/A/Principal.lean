module

public import ATG.A.ColumnBasis
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! The optimum is attained. A mass transfer along a basis exchange
forces triangularity in every basis used by an optimal mixture. -/

@[expose] public section
noncomputable section
namespace ATG.A
open Finset

variable {E K : Type} [Fintype E] [DecidableEq E] [Fintype K] {Z : Matrix K E ℂ}
    {B : Finset E} {L : Matrix E K ℂ} {p : Finset E → ℝ} {b : ℝ}

def Distribution (Z : Matrix K E ℂ) (p : Finset E → ℝ) : Prop :=
  (∀ B, 0 ≤ p B) ∧ ∑ B, p B = 1 ∧ ∀ B, 0 < p B → ColumnBasis Z B

def loadAt (p : Finset E → ℝ) (i : E) : ℝ :=
  ∑ B, if i ∈ B then p B else 0

def basePolytope (Z : Matrix K E ℂ) : Set (E → ℝ) :=
  {u | ∃ p, Distribution Z p ∧ loadAt p = u}

def objective (b : ℝ) (u : E → ℝ) : ℝ := ∑ i, u i ^ b

def OptimalMix (Z : Matrix K E ℂ) (b : ℝ) (p : Finset E → ℝ) : Prop :=
  Distribution Z p ∧ IsMaxOn (objective b) (basePolytope Z) (loadAt p)

theorem active_basis (hp : Distribution Z p) : ∃ B, 0 < p B := by
  by_contra! hn
  have h0 : ∑ B, p B ≤ 0 := sum_nonpos (fun _ _ => hn _)
  rw [hp.2.1] at h0
  linarith

theorem positive_load (hp : Distribution Z p) (hB : 0 < p B) {i} (hi : i ∈ B) :
    0 < loadAt p i := by
  refine lt_of_lt_of_le hB ?_
  have hh := single_le_sum (f := fun D => if i ∈ D then p D else 0)
    (fun D _ => ite_nonneg (hp.1 D) le_rfl) (mem_univ B)
  rwa [ite_eq_left hi] at hh

theorem load_nonneg (hp : Distribution Z p) (i : E) : 0 ≤ loadAt p i :=
  sum_nonneg fun D _ => ite_nonneg (hp.1 D) le_rfl

theorem optimal_exists (Z : Matrix K E ℂ) (hb : 0 < b) : ∃ p, OptimalMix Z b p := by
  classical
  let S := {q | Distribution Z q}
  have hs : IsCompact S := by
    have he : S = Set.Icc (0 : Finset E → ℝ) 1 ∩ {q | ∑ D, q D = 1} ∩
        ⋂ D, {q | q D ≤ 0 ∨ ColumnBasis Z D} := by
      ext q
      simp only [S, Set.mem_ofPred_eq, Distribution, Set.mem_inter_iff, Set.mem_Icc,
        Set.mem_iInter]
      refine ⟨fun h => ⟨⟨⟨h.1, fun D => ?_⟩,h.2.1⟩,fun D =>
        or_iff_not_imp_left.mpr (fun hn => h.2.2 D (lt_of_not_ge hn))⟩,
        fun h => ⟨h.1.1.1, h.1.2, fun D hd => (h.2 D).resolve_left hd.not_ge⟩⟩
      exact (single_le_sum (f := q) (fun B _ => h.1 B) (mem_univ D)).trans_eq h.2.1
    rw [he]
    refine (isCompact_Icc.inter_right (isClosed_eq (by fun_prop) continuous_const)).inter_right
      (isClosed_iInter fun D => ?_)
    by_cases hd : ColumnBasis Z D
    · simp [hd]
    · simp only [hd, or_false]
      exact isClosed_le (continuous_apply D) continuous_const
  obtain ⟨B,hB⟩ := some_basis Z
  have hne : S.Nonempty := by
    refine ⟨fun D => if B = D then 1 else 0, fun D => by by_cases h : B = D <;> simp [h], by simp, ?_⟩
    intro D hd
    by_cases he : B = D
    · exact he ▸ hB
    · simp [he] at hd
  have hc : Continuous (fun q => objective b (loadAt (E := E) q)) := by
    apply continuous_finsetSum
    intro i _
    refine Continuous.rpow_const ?_ (fun _ => Or.inr hb.le)
    apply continuous_finsetSum
    intro D _
    by_cases h : i ∈ D <;> simp only [h, ↓reduceIte] <;> fun_prop
  obtain ⟨q,hq,hm⟩ := hs.exists_isMaxOn hne hc.continuousOn
  refine ⟨q,hq,?_⟩
  rintro _ ⟨r, hr,rfl⟩
  exact hm hr

theorem transfer_strict {x y d : ℝ} (hb : 0 < b) (hb' : b < 1)
    (hy : 0 ≤ y) (hd : 0 < d) (hl : d < x - y) :
    x ^ b + y ^ b < (x - d) ^ b + (y + d) ^ b := by
  let t := d / (x - y)
  have hxy : y < x := by linarith
  have ht : 0 < t := div_pos hd (by linarith)
  have ht' : 0 < 1 - t := sub_pos.mpr ((div_lt_one (by linarith)).mpr hl)
  have he : t * (x-y) = d := div_mul_cancel₀ _ (by linarith)
  have h := (Real.strictConcaveOn_rpow hb hb').2
  have h₁ := h (x := x) (y := y) (show 0 ≤ x by linarith) hy hxy.ne' ht' ht (by ring)
  have h₂ := h (x := y) (y := x) hy (show 0 ≤ x by linarith) hxy.ne ht' ht (by ring)
  simp only [smul_eq_mul] at h₁ h₂
  rw [show (1 - t) * x + t * y = x - d by linarith] at h₁
  rw [show (1 - t) * y + t * x = y + d by linarith] at h₂
  linarith

theorem optimal_exchange (hp : OptimalMix Z b p) (hb : 0 < b) (hb' : b < 1)
    (hB : 0 < p B) {i j : E} (hi : i ∈ B) (hj : j ∉ B)
    (hD : ColumnBasis Z (insert j (B.erase i))) : loadAt p i ≤ loadAt p j := by
  classical
  by_contra! hji
  let d := min (p B) ((loadAt p i - loadAt p j) / 2)
  have hd : 0 < d := lt_min hB (by linarith)
  have hdb : d ≤ p B := min_le_left _ _
  have hd' : d < loadAt p i - loadAt p j := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  let D := insert j (B.erase i)
  let q := fun A => p A - (if B = A then d else 0) + (if D = A then d else 0)
  have hq : Distribution Z q := by
    refine ⟨fun A => ?_, ?_, fun A hA => ?_⟩
    · exact add_nonneg (sub_nonneg.mpr (by split; subst A; exact hdb; exact hp.1.1 _))
        (by split <;> linarith)
    · simp [q, sum_add_distrib, sum_sub_distrib, hp.1.2.1]
    · by_cases he : D = A
      · exact he ▸ hD
      · apply hp.1.2.2
        simp only [q, he, ↓reduceIte] at hA
        split at hA <;> linarith
  have hm : objective b (loadAt q) ≤ objective b (loadAt p) :=
    hp.2 (show loadAt q ∈ basePolytope Z from ⟨q,hq,rfl⟩)
  have he (k : E) : loadAt q k =
      loadAt p k - (if k ∈ B then d else 0) + (if k ∈ D then d else 0) := by
    have hg (A : Finset E) :
        (if k ∈ A then q A else 0) = (if k ∈ A then p A else 0) -
          (if B = A then (if k ∈ A then d else 0) else 0) +
          (if D = A then (if k ∈ A then d else 0) else 0) := by
      by_cases hh : k ∈ A <;> simp [q,hh]
    simp only [loadAt, hg, sum_add_distrib, sum_sub_distrib, sum_ite_eq, mem_univ, ↓reduceIte]
  have hij := ne_of_mem_of_not_mem hi hj
  have h₁ : loadAt q i = loadAt p i - d := by simp [he, hi, D, hij]
  have h₂ : loadAt q j = loadAt p j + d := by simp [he, hj, D]
  have h₃ (k : E) (hi' : k ≠ i) (hj' : k ≠ j) : loadAt q k = loadAt p k := by
    simp [he, D, hi', hj']
  have h' := transfer_strict hb hb' (load_nonneg hp.1 j) hd hd'
  let s := (univ.erase i).erase j
  have he' : ∑ k ∈ s, loadAt q k ^ b = ∑ k ∈ s, loadAt p k ^ b := by
    apply sum_congr rfl
    intro k hk
    rw [h₃ _ (mem_erase.mp (mem_erase.mp hk).2).1 (mem_erase.mp hk).1]
  have hx (r : Finset E → ℝ) : objective b (loadAt r) =
      ∑ k ∈ s, loadAt r k ^ b + loadAt r j ^ b + loadAt r i ^ b := by
    unfold objective
    rw [← sum_erase_add _ _ (mem_univ i),
      ← sum_erase_add _ _ (mem_erase.mpr ⟨hij.symm,mem_univ j⟩)]
  rw [hx q,hx p, he',h₁,h₂] at hm
  linarith

theorem triangular (hp : OptimalMix Z b p) (hb : 0 < b) (hb' : b < 1)
    (hB : 0 < p B) (h : Reads Z B L) {i j : E}
    (hi : i ∈ B) (hn : (L * Z) i j ≠ 0) : loadAt p i ≤ loadAt p j := by
  by_cases hj : j ∈ B
  · by_cases he : i = j
    · rw [he]
    · simp [h i hi j hj, delta, he] at hn
  exact optimal_exchange hp hb hb' hB hi hj
    (pivot_basis (hp.1.2.2 B hB) h hi hj hn)

end ATG.A
