module

public import ATG.A.Cover

/-! Round the masses of the bases upwards. The overcount is bounded
independently of the scale, so no rationality theorem is needed. -/

@[expose] public section
noncomputable section
namespace ATG.A
open Finset

variable {E K : Type} [Fintype E] [DecidableEq E] [Fintype K] {Z : Matrix K E ℂ}
    {B : Finset E} {L : Matrix E K ℂ} {p : Finset E → ℝ} {b : ℝ} {f : Evaluation}

theorem round_bases (hp : Distribution Z p) (N : ℕ) (hN : 0 < N) :
    ∃ (q : ℕ) (G : Fin q → Finset E), 0 < q ∧ q ≤ N + Fintype.card (Finset E) ∧
      (∀ l, 0 < p (G l)) ∧
      ∀ i, ⌈(N:ℝ) * loadAt p i⌉₊ ≤ Fintype.card {l : Fin q // i ∈ G l} := by
  let r := fun D => ⌈(N:ℝ) * p D⌉₊
  let J := Σ D, Fin (r D)
  let e := Fintype.equivFin J
  let G := fun l => (e.symm l).1
  have hq : Fintype.card J = ∑ D, r D := by simp [J,Fintype.card_sigma]
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  have ht (D) : 0 ≤ (N:ℝ) * p D := mul_nonneg hn.le (hp.1 _)
  have hs : ∑ D, (N:ℝ) * p D = N := by rw [← mul_sum,hp.2.1,mul_one]
  refine ⟨Fintype.card J,G,?_,?_,?_,?_⟩
  · have hh : (0:ℝ) < Fintype.card J := by
      rw [hq,Nat.cast_sum]
      exact hn.trans_le (hs.ge.trans (sum_le_sum fun D _ => Nat.le_ceil _))
    exact_mod_cast hh
  · have hh : (Fintype.card J : ℝ) ≤ (N:ℝ) + Fintype.card (Finset E) := by
      rw [hq,Nat.cast_sum]
      calc
        _ ≤ ∑ D, ((N:ℝ) * p D + 1) := sum_le_sum fun D _ => (Nat.ceil_lt_add_one (ht D)).le
        _ = _ := by simp [sum_add_distrib,hs]
    exact_mod_cast hh
  · intro l
    have hh : 0 < (N:ℝ) * p (G l) := Nat.ceil_pos.mp (Fin.pos (e.symm l).2)
    exact pos_of_mul_pos_right hh hn.le
  · intro i
    have he : Fintype.card {l : Fin (Fintype.card J) // i ∈ G l} =
        ∑ D, if i ∈ D then r D else 0 := by
      rw [show Fintype.card {l : Fin (Fintype.card J) // i ∈ G l} =
        ∑ l, (if i ∈ G l then (1:ℕ) else 0) by simp [Fintype.card_subtype],← e.sum_comp]
      simp only [J,G,Fintype.sum_sigma,Equiv.symm_apply_apply]
      apply sum_congr rfl
      intro D _
      by_cases hi : i ∈ D <;> simp [hi]
    rw [he, Nat.ceil_le, Nat.cast_sum,loadAt,mul_sum]
    apply sum_le_sum
    intro D _
    by_cases hi : i ∈ D
    · simpa [hi,r] using Nat.le_ceil ((N:ℝ) * p D)
    simp [hi]

theorem round_limit {m t v c : ℝ} (hb : 0 < b) (hm : 0 < m) (ht : 0 < t)
    (hv : 0 ≤ v) (hc : 0 ≤ c)
    (h : ∀ N : ℕ, 0 < N → ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ N + c ∧
      m * ((⌈(N:ℝ) * t⌉₊ : ℝ) / q) ^ b ≤ v) : m * t ^ b ≤ v := by
  by_contra! hn
  let s := (v / m) ^ b⁻¹
  have hs : 0 ≤ s := Real.rpow_nonneg (div_nonneg hv hm.le) _
  have hsb : s ^ b = v / m := Real.rpow_inv_rpow (div_nonneg hv hm.le) hb.ne'
  have hst : s < t := by
    by_contra! hn'
    have hx := Real.rpow_le_rpow ht.le hn' hb.le
    rw [hsb,le_div_iff₀ hm] at hx
    linarith
  obtain ⟨N,hN⟩ := exists_nat_gt (s * c / (t - s))
  have hN' : 0 < (N:ℝ) := lt_of_le_of_lt (by positivity) hN
  rw [div_lt_iff₀ (by linarith : 0 < t - s)] at hN
  obtain ⟨q,hq,hq',hbound⟩ := h N (by exact_mod_cast hN')
  have hlt : s < (⌈(N:ℝ) * t⌉₊ : ℝ) / q := by
    apply (lt_div_iff₀ (by positivity : 0 < (q:ℝ))).mpr
    apply lt_of_lt_of_le _ (Nat.le_ceil _)
    nlinarith [mul_le_mul_of_nonneg_left hq' hs]
  have hr := Real.rpow_lt_rpow hs hlt hb
  rw [hsb,div_lt_iff₀ hm] at hr
  linarith

theorem lower_level (hs : SpectralCopying) (hb : 0 < b) (hb' : b < 1) (hf : Weighted b f)
    (hp : OptimalMix Z b p) (hB : 0 < p B) (h : Reads Z B L) {t}
    (ht : t ∈ univ.image (loadAt p)) :
    (levelSet p t).card * t ^ b ≤ f (listTensor (graded (loadAt p) (coords B L Z) {t})) := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
  let t := loadAt p i
  have hm : 0 < (levelSet p t).card := card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,rfl⟩⟩
  rcases (load_nonneg hp.1 i).eq_or_lt with hz|ht'
  · rw [← hz,Real.zero_rpow hb.ne',mul_zero]
    exact weighted_nonneg hb' hf _
  refine round_limit (c := (Fintype.card (Finset E) : ℝ)) hb (by exact_mod_cast hm) ht'
    (weighted_nonneg hb' hf _) (by positivity) ?_
  intro N hN
  obtain ⟨q,G,hq,hq',hG,hl⟩ := round_bases hp.1 N hN
  refine ⟨q,hq,by exact_mod_cast hq', ?_⟩
  have ha : 0 < ⌈(N:ℝ) * t⌉₊ := Nat.ceil_pos.mpr (mul_pos (by positivity) ht')
  apply cover_bound hs hb hb' hf _ _ ha hq G
  · intro l
    obtain ⟨M,hM⟩ := (hp.1.2.2 _ (hG l)).1
    exact ⟨M * Z,read_level hp hb hb' hB h (hG l) hM t⟩
  · intro j hj
    have hj' : loadAt p j = t := (mem_filter.mp hj).2
    exact hj' ▸ hl j

theorem weighted_lower (hs : SpectralCopying) (hc : SpectralClosure)
    (hb : 0 < b) (hb' : b < 1) (hf : Weighted b f) (hp : OptimalMix Z b p) :
    objective b (loadAt p) ≤ f (listTensor Z) := by
  obtain ⟨D,hD⟩ := active_basis hp.1
  obtain ⟨M,hM⟩ := (hp.1.2.2 _ hD).1
  rw [← coords_value hf.1 (hp.1.2.2 _ hD) hM]
  apply le_trans _ (total_grade (u := loadAt p) hc hb' hf (fun i j hn =>
    (coords_support hp hb hb' hD hM hn).2.2))
  unfold objective
  rw [← sum_fiberwise_of_maps_to' (s := univ) (t := univ.image (loadAt p))
    (g := loadAt p) (fun i hi => mem_image_of_mem _ hi) (fun t => t ^ b)]
  apply sum_le_sum
  intro t ht
  rw [sum_const,nsmul_eq_mul]
  exact lower_level hs hb hb' hf hp hD hM ht

end ATG.A
