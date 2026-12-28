module

public import ATG.A.Entropy

/-! Identification of the levels by density and equality in the
dimension bound. A zero load is precisely a loop. -/

@[expose] public section
noncomputable section
namespace ATG.A
open Finset

variable {E K : Type} [Fintype E] [DecidableEq E] [Fintype K] {Z : Matrix K E ℂ}
    {p : Finset E → ℝ} {b : ℝ}

theorem zero_load (hp : OptimalMix Z b p) (hb : 0 < b) (hb' : b < 1) (j : E) :
    loadAt p j = 0 ↔ ∀ k, Z k j = 0 := by
  constructor
  · intro hz k
    obtain ⟨D,hD⟩ := active_basis hp.1
    obtain ⟨M,hM⟩ := (hp.1.2.2 _ hD).1
    rw [← recover_columns (hp.1.2.2 _ hD) hM]
    apply sum_eq_zero
    intro i hi
    have he : (M * Z) i j = 0 := by
      by_contra hn
      have hh := triangular hp hb hb' hD hM hi hn
      linarith [positive_load hp.1 hD hi]
    rw [he,mul_zero]
  · intro hz
    apply sum_eq_zero
    intro D _
    by_cases hj : j ∈ D
    · rcases (hp.1.1 D).eq_or_lt with hd|hd
      · simp [← hd]
      obtain ⟨M,hM⟩ := (hp.1.2.2 _ hd).1
      have hh := hM j hj j hj
      simp [delta,Matrix.mul_apply,hz] at hh
    simp [hj]

theorem density_step (hp : OptimalMix Z b p) (hb : 0 < b) (hb' : b < 1)
    (t : ℝ) (S : Finset E) (hs : ∀ j ∈ S, t ≤ loadAt p j) :
    (S.card : ℝ) * t ≤ (colRank Z (belowSet p t ∪ S) : ℝ) - colRank Z (belowSet p t) ∧
    ((S.card : ℝ) * t = (colRank Z (belowSet p t ∪ S) : ℝ) - colRank Z (belowSet p t) →
      S ⊆ levelSet p t) := by
  have hd : Disjoint (belowSet p t) S := disjoint_left.mpr
    (fun j hj hj' => ((mem_filter.mp hj).2).not_ge (hs j hj'))
  have he := (prefix_load hp hb hb' (belowSet p t)).2 (by
    simp [belowSet]; exact fun _ _ h h' => h.trans_lt h')
  have hu := (prefix_load hp hb hb' (belowSet p t ∪ S)).1
  rw [sum_union hd,he] at hu
  have hl := sum_le_sum hs
  rw [sum_const,nsmul_eq_mul] at hl
  refine ⟨by linarith, fun h j hj => mem_filter.mpr ⟨mem_univ _,?_⟩⟩
  have hsum : ∑ _j ∈ S, t = ∑ j ∈ S, loadAt p j := by
    rw [sum_const,nsmul_eq_mul]; linarith
  exact ((sum_eq_sum_iff_of_le hs).mp hsum j hj).symm

def DenseList (Z : Matrix K E ℂ) : Prop :=
  ∀ S, (S.card : ℝ) * ((colRank Z univ : ℝ) / Fintype.card E) ≤ colRank Z S

theorem dense_iff (hp : OptimalMix Z b p) (hb : 0 < b) (hb' : b < 1) [Nonempty E] :
    DenseList Z ↔ ∀ i, loadAt p i = (colRank Z univ : ℝ) / Fintype.card E := by
  let t := (colRank Z univ : ℝ) / Fintype.card E
  constructor
  · intro hd
    have hn : 0 < (Fintype.card E : ℝ) := by exact_mod_cast Fintype.card_pos
    have hl (i : E) : t ≤ loadAt p i := by
      by_contra! hi
      have h₁ := hd (belowSet p t)
      have h₂ := (prefix_load hp hb hb' (belowSet p t)).2 (by
        simp [belowSet]; exact fun _ _ h h' => h.trans_lt h')
      have h₃ : ∑ j ∈ belowSet p t, loadAt p j < ∑ _j ∈ belowSet p t, t :=
        sum_lt_sum_of_nonempty ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩ (fun j hj => (mem_filter.mp hj).2)
      rw [sum_const,nsmul_eq_mul,h₂] at h₃
      exact h₃.not_ge h₁
    have he : ∑ _i : E,t = ∑ i,loadAt p i := by
      rw [sum_const,nsmul_eq_mul,card_univ,(prefix_load hp hb hb' univ).2 (by simp)]
      exact mul_div_cancel₀ _ hn.ne'
    exact fun i => ((sum_eq_sum_iff_of_le (fun i _ => hl i)).mp he i (mem_univ i)).symm
  · intro hh S
    have hu := (prefix_load hp hb hb' S).1
    simpa [hh] using hu

theorem dense_dimension (hp : OptimalMix Z b p) (hb : 0 < b) (hb' : b < 1) [Nonempty E] :
    objective b (loadAt p) ≤ (Fintype.card E : ℝ)^(1-b) * (colRank Z univ : ℝ)^b ∧
    (objective b (loadAt p) = (Fintype.card E : ℝ)^(1-b) * (colRank Z univ : ℝ)^b ↔
      DenseList Z) := by
  let m := (Fintype.card E : ℝ)
  have hm : 0 < m := by unfold m; exact_mod_cast Fintype.card_pos
  let w := fun _ : E => m⁻¹
  have hw (i : E) (_ : i ∈ univ) : 0 < w i := inv_pos.mpr hm
  have hs : ∑ i,w i = 1 := by rw [sum_const,nsmul_eq_mul,card_univ]; exact mul_inv_cancel₀ hm.ne'
  have hu (i : E) (_ : i ∈ univ) : loadAt p i ∈ Set.Ici (0:ℝ) := load_nonneg hp.1 _
  have h := Real.strictConcaveOn_rpow hb hb'
  have h₁ := h.concaveOn.le_map_sum (fun i hi => (hw i hi).le) hs hu
  have h₂ := h.map_sum_eq_iff hw hs hu
  have he : ∑ i, w i • loadAt p i = (colRank Z univ : ℝ) / m := by
    simp only [smul_eq_mul,w,← mul_sum]
    rw [(prefix_load hp hb hb' univ).2 (by simp),div_eq_mul_inv,mul_comm]
  have hg : ∑ i,w i • loadAt p i ^ b = m⁻¹ * objective b (loadAt p) := by
    simp [objective,w,mul_sum]
  have hq : ((colRank Z univ : ℝ) / m) ^ b = m⁻¹ * (m ^ (1-b) * (colRank Z univ : ℝ) ^ b) := by
    rw [Real.div_rpow (by positivity) hm.le,Real.rpow_sub hm,Real.rpow_one]
    field_simp
  rw [he,hg,hq] at h₁ h₂
  rw [dense_iff hp hb hb']
  refine ⟨le_of_mul_le_mul_left h₁ (inv_pos.mpr hm),?_⟩
  rw [mul_right_inj' (inv_pos.mpr hm).ne'] at h₂
  simpa [eq_comm] using h₂

end ATG.A
