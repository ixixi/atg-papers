module

public import ATG.A.Probes

/-! The exponential sum for a list, endpoint data and the precise
integer restrictions on a nonzero difference of two profiles. -/

@[expose] public section
noncomputable section
namespace ATG.A
open Finset

variable {E K E' K' : Type} [Fintype E] [DecidableEq E] [Fintype K]
    [Fintype E'] [DecidableEq E'] [Fintype K']
    {Z : Matrix K E ℂ} {Y : Matrix K' E' ℂ} {b c : ℝ}
    {p : Finset E → ℝ} {q : Finset E' → ℝ}

def probe (p : Finset E → ℝ) (s : ℝ) := ∑ i, if 0 < loadAt p i then loadAt p i ^ s else 0

theorem probe_sum (s : ℝ) {S : Finset ℝ} (hS : positiveLevels p ⊆ S)
    (hs : ∀ t ∈ S, 0 < t) :
    probe p s = ∑ t ∈ S, ((levelSet p t).card:ℝ) * t ^ s := by
  let D := univ.filter (fun i => 0 < loadAt p i)
  have hD (i) (h : i ∈ D) : loadAt p i ∈ S :=
    hS (mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ i),(mem_filter.mp h).2⟩)
  unfold probe
  rw [← sum_filter,← sum_fiberwise_of_maps_to' hD (fun t => t ^ s)]
  apply sum_congr rfl
  intro t ht
  have he : D.filter (fun i => loadAt p i = t) = levelSet p t := by
    ext i
    simp [D,levelSet]
    exact fun h => h.symm ▸ hs _ ht
  rw [he,sum_const,nsmul_eq_mul]

theorem probe_continuous (p : Finset E → ℝ) : Continuous (probe p) := by
  apply continuous_finsetSum
  intro i _
  split
  · exact Real.continuous_const_rpow (by positivity)
  exact continuous_const

theorem probe_value (hs : SingletonExistence) (hp : OptimalMix Z b p)
    (hb : 0 < b) (hb' : b < 1) (hc : 0 < c) (hc' : c < 1) :
    probe p c = valueCurve Z (1-c) := by
  rw [curve_load hs hp hb hb' hc hc',level_expansion hp hc (Subset.refl _)]
  exact probe_sum c (Subset.refl _) (fun _ h => (mem_filter.mp h).2)

theorem probe_zero (hp : OptimalMix Z b p) (hb : 0 < b) (hb' : b < 1) :
    probe p 0 = ((univ.filter (fun j => ¬∀ k, Z k j = 0)).card:ℝ) := by
  have he (j) : 0 < loadAt p j ↔ ¬∀ k, Z k j = 0 := by
    rw [← zero_load hp hb hb']
    exact ⟨fun h => h.ne',fun h => lt_of_le_of_ne (load_nonneg hp.1 j) (Ne.symm h)⟩
  simp [probe,he]

theorem probe_one (hp : OptimalMix Z b p) (hb : 0 < b) (hb' : b < 1) :
    probe p 1 = (colRank Z univ:ℝ) := by
  rw [← (prefix_load hp hb hb' univ).2 (by simp)]
  apply sum_congr rfl
  intro i _
  rcases (load_nonneg hp.1 i).eq_or_lt with h|h
  · simp [← h]
  simp [h]

def SameProfile (Z : Matrix K E ℂ) (p : Finset E → ℝ)
    (Y : Matrix K' E' ℂ) (q : Finset E' → ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → (levelSet p t).card = (levelSet q t).card ∧
    levelRank Z p t = levelRank Y q t

def sizeDiff (p : Finset E → ℝ) (q : Finset E' → ℝ) (t : ℝ) : ℤ :=
  ((levelSet p t).card:ℤ) - (levelSet q t).card

def disagreements (p : Finset E → ℝ) (q : Finset E' → ℝ) :=
  (positiveLevels p ∪ positiveLevels q).filter (fun t => sizeDiff p q t ≠ 0)

theorem disagreement_iff (hp : OptimalMix Z b p) (hb : 0 < b) (hb' : b < 1)
    (hq : OptimalMix Y c q) (hc : 0 < c) (hc' : c < 1) :
    (disagreements p q).Nonempty ↔ ¬ SameProfile Z p Y q := by
  constructor
  · rintro ⟨t,ht⟩ h
    obtain ⟨hu,hd⟩ := mem_filter.mp ht
    have ht' : 0 < t := (mem_union.mp hu).elim
      (fun h => (mem_filter.mp h).2) (fun h => (mem_filter.mp h).2)
    exact hd (by simp [sizeDiff,(h t ht').1])
  intro h
  by_contra hn
  apply h
  intro t ht
  have he : (levelSet p t).card = (levelSet q t).card := by
    by_contra hne
    have hd : sizeDiff p q t ≠ 0 := by simp [sizeDiff,sub_eq_zero,hne]
    apply hn
    refine ⟨t,mem_filter.mpr ⟨?_,hd⟩⟩
    rcases (levelSet p t).eq_empty_or_nonempty with hp|⟨i,hi⟩
    · rcases (levelSet q t).eq_empty_or_nonempty with hq|⟨j,hj⟩
      · simp [hp,hq] at hne
      exact mem_union_right _ (mem_filter.mpr ⟨mem_image.mpr
        ⟨j,mem_univ _,(mem_filter.mp hj).2⟩,ht⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨mem_image.mpr
      ⟨i,mem_univ _,(mem_filter.mp hi).2⟩,ht⟩)
  have hr : (levelRank Z p t:ℝ) = levelRank Y q t := by
    rw [(level_size hp hb hb' t).1,(level_size hq hc hc' t).1,he]
  exact ⟨he,by exact_mod_cast hr⟩

theorem level_bounds (hp : OptimalMix Z b p) {t : ℝ} (ht : t ∈ positiveLevels p) :
    0 < t ∧ t ≤ 1 := by
  obtain ⟨hj,h⟩ := mem_filter.mp ht
  obtain ⟨j,_,rfl⟩ := mem_image.mp hj
  exact ⟨h,(sum_le_sum (fun D _ => show (if j ∈ D then p D else 0) ≤ p D from
    by split; exact le_rfl; exact hp.1.1 _)).trans_eq hp.1.2.1⟩

theorem disagreement_data (hp : OptimalMix Z b p) (hb : 0 < b) (hb' : b < 1)
    (hq : OptimalMix Y c q) (hc : 0 < c) (hc' : c < 1)
    {M : ℕ} (hM : Fintype.card E ≤ M) (hM' : Fintype.card E' ≤ M)
    (t) (ht : t ∈ disagreements p q) :
    0 < t ∧ t ≤ 1 ∧ sizeDiff p q t ≠ 0 ∧ (sizeDiff p q t).natAbs ≤ M ∧
      ∃ r : ℤ, (sizeDiff p q t:ℝ) * t = r := by
  obtain ⟨hu,hd⟩ := mem_filter.mp ht
  have ht' := (mem_union.mp hu).elim (level_bounds hp) (level_bounds hq)
  refine ⟨ht'.1,ht'.2,hd,?_,(levelRank Z p t:ℤ) - levelRank Y q t,?_⟩
  · have h₁ := (levelSet p t).card_le_univ
    have h₂ := (levelSet q t).card_le_univ
    unfold sizeDiff
    omega
  simp [sizeDiff,sub_mul,(level_size hp hb hb' t).1,(level_size hq hc hc' t).1]

theorem probe_difference (p : Finset E → ℝ) (q : Finset E' → ℝ) (s : ℝ) :
    probe p s - probe q s = ∑ t ∈ disagreements p q, (sizeDiff p q t:ℝ) * t ^ s := by
  have ht (t : ℝ) (h : t ∈ positiveLevels p ∪ positiveLevels q) : 0 < t :=
    (mem_union.mp h).elim (fun h => (mem_filter.mp h).2) (fun h => (mem_filter.mp h).2)
  rw [probe_sum s subset_union_left ht,probe_sum s subset_union_right ht,disagreements,
    sum_filter_of_ne (by intro x _ h he; simp [he] at h)]
  simp [sizeDiff,sub_mul,sum_sub_distrib]

theorem arbitrary_recovery (hp : OptimalMix Z b p) (hb : 0 < b) (hb' : b < 1)
    (hq : OptimalMix Y c q) (hc : 0 < c) (hc' : c < 1)
    {B : Finset ℝ} (hB : (disagreements p q).card ≤ B.card) :
    (∀ s ∈ B, probe p s = probe q s) ↔ SameProfile Z p Y q := by
  rw [← not_iff_not,← disagreement_iff hp hb hb' hq hc hc']
  constructor
  · intro h
    by_contra hn
    obtain ⟨s,_,hs⟩ := not_forall.mp h |>.imp (fun _ h => not_forall.mp h)
    exact hs (sub_eq_zero.mp (by rw [probe_difference,not_nonempty_iff_eq_empty.mp hn,sum_empty]))
  rintro ⟨t,ht⟩ h
  apply (not_lt.mpr hB)
  refine distinct_zeros _ _ (fun u => (sizeDiff p q u:ℝ)) ?_ ⟨t,ht,?_⟩ ?_
  · intro u hu
    exact (mem_union.mp (mem_filter.mp hu).1).elim
      (fun h => (mem_filter.mp h).2) (fun h => (mem_filter.mp h).2)
  · exact_mod_cast (mem_filter.mp ht).2
  intro s hs
  rw [← probe_difference,h s hs,sub_self]

theorem any_sample_count {k : ℕ} (hp : (positiveLevels p).card ≤ k)
    (hq : (positiveLevels q).card ≤ k) :
    (disagreements p q).card ≤ 2*k :=
  (card_filter_le _ _).trans (sample_count hp hq)

end ATG.A
