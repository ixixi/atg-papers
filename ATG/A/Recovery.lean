module

public import ATG.A.Minimum
public import ATG.A.Planar.Band

/-! The principal loads do not depend on the wire exponent.
Equally spaced interior samples identify the positive block data. -/

@[expose] public section
noncomputable section
namespace ATG.A
open Finset

variable {E K E' K' : Type} [Fintype E] [DecidableEq E] [Fintype K]
    [Fintype E'] [DecidableEq E'] [Fintype K']
    {Z : Matrix K E ℂ} {Y : Matrix K' E' ℂ} {b c : ℝ}
    {p : Finset E → ℝ} {q : Finset E' → ℝ}

theorem optimal_load (hp : OptimalMix Z b p) (hb : 0 < b) (hb' : b < 1)
    {s : Finset E → ℝ} (hs : OptimalMix Z c s) (hc : 0 < c) (hc' : c < 1) :
    loadAt p = loadAt s := by
  funext i
  by_contra hn
  let t := min (loadAt p i) (loadAt s i)
  let g := fun j => loadAt p j - loadAt s j
  have h₁ : 0 ≤ ∑ j ∈ throughSet p t, g j := by
    unfold g
    rw [sum_sub_distrib, (prefix_load hp hb hb' (throughSet p t)).2
      (fun _ _ h hj => mem_filter.mpr ⟨mem_univ _,h.trans (mem_filter.mp hj).2⟩)]
    exact sub_nonneg.mpr (prefix_load hs hc hc' _).1
  have h₂ : ∑ j ∈ throughSet s t, g j ≤ 0 := by
    unfold g
    rw [sum_sub_distrib, (prefix_load hs hc hc' (throughSet s t)).2
      (fun _ _ h hj => mem_filter.mpr ⟨mem_univ _,h.trans (mem_filter.mp hj).2⟩)]
    exact sub_nonpos.mpr (prefix_load hp hb hb' _).1
  have h₃ : ∑ j ∈ throughSet p t, g j < ∑ j ∈ throughSet s t, g j := by
    simp only [throughSet,sum_filter,g]
    apply sum_lt_sum
    · intro j _
      split <;> split <;> linarith
    refine ⟨i,mem_univ _,?_⟩
    rcases lt_or_gt_of_ne hn with h|h
    · rw [show t = _ from min_eq_left h.le,ite_eq_left le_rfl,ite_eq_right h.not_ge]
      linarith
    rw [show t = _ from min_eq_right h.le,ite_eq_right h.not_ge,ite_eq_left le_rfl]
    linarith
  linarith

def valueCurve (Z : Matrix K E ℂ) (a : ℝ) := sInf (weightedRange (1-a) Z)

theorem curve_load (hp : OptimalMix Z b p)
    (hb : 0 < b) (hb' : b < 1) (hc : 0 < c) (hc' : c < 1) :
    valueCurve Z (1-c) = objective c (loadAt p) := by
  obtain ⟨s,hs⟩ := optimal_exists Z hc
  obtain ⟨Q,_,hmin,hmax⟩ := minimum_attained hc hc' (sub_nonneg.mpr hc'.le)
    le_rfl (add_zero _) Z
  have hm : IsGreatest (objective c '' basePolytope Z) (objective c (loadAt s)) :=
    ⟨⟨_,⟨s,hs.1,rfl⟩,rfl⟩,by rintro _ ⟨_,h,rfl⟩; exact hs.2 h⟩
  rw [valueCurve,sub_sub_cancel,hmin.csInf_eq,hmax.unique hm, optimal_load hp hb hb' hs hc hc']

def positiveLevels (p : Finset E → ℝ) : Finset ℝ := (univ.image (loadAt p)).filter (0 < ·)

theorem level_expansion (hp : OptimalMix Z b p) (hc : 0 < c)
    {S : Finset ℝ} (hS : positiveLevels p ⊆ S) :
    objective c (loadAt p) = ∑ t ∈ S, ((levelSet p t).card:ℝ) * t^c := by
  let T := univ.image (loadAt p)
  have he : objective c (loadAt p) = ∑ t ∈ T, ((levelSet p t).card:ℝ) * t^c := by
    unfold objective
    rw [← sum_fiberwise_of_maps_to' (s := univ) (t := T)
      (g := loadAt p) (fun i hi => mem_image_of_mem _ hi) (fun t => t^c)]
    simp [levelSet]
  rw [he]
  apply sum_congr_of_eq_on_inter
  · intro t ht hn
    have hn' : ¬0 < t := fun h => hn (hS (mem_filter.mpr ⟨ht,h⟩))
    obtain ⟨i,_,rfl⟩ := mem_image.mp ht
    rw [le_antisymm (not_lt.mp hn') (load_nonneg hp.1 _),Real.zero_rpow hc.ne',mul_zero]
  · intro t _ hn
    have h₁ : levelSet p t = ∅ :=
      eq_empty_iff_forall_notMem.mpr (fun i hi =>
        hn (mem_image.mpr ⟨i,mem_univ _,(mem_filter.mp hi).2⟩))
    simp [h₁]
  · intros; rfl

theorem moments_unique (S : Finset ℝ) {a : ℝ} (ha : 0 < a)
    (hs : ∀ t ∈ S, 0 < t) (m : ℝ → ℝ)
    (h : ∀ i : ℕ, i < S.card → ∑ t ∈ S, m t * t^(a * ((i:ℝ) + 1)) = 0) :
    ∀ t ∈ S, m t = 0 := by
  let e : Fin S.card ≃ ↥S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let u := fun j => (e j).val ^ a
  let v := fun j => m (e j).val * u j
  have hp (j) := hs _ (e j).property
  have hu : Function.Injective u := by
    intro i j hij
    exact e.injective (Subtype.ext ((Real.rpow_left_inj (hp i).le (hp j).le ha.ne').mp hij))
  have hv : v = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hu
    intro i
    rw [← h i.val i.isLt,sum_subtype S (fun _ => Iff.rfl)
      (fun t => m t * t^(a * ((i.val:ℝ)+1))), ← e.sum_comp]
    apply sum_congr rfl
    intro j _
    rw [mul_add a, mul_one, Real.rpow_add (hp j), Real.rpow_mul_natCast (hp j).le]
    unfold v u
    ring
  intro t ht
  obtain ⟨j,hj⟩ := e.surjective ⟨t,ht⟩
  have he := congrFun hv j
  simp only [v,u,hj,Pi.zero_apply] at he
  exact (mul_eq_zero.mp he).resolve_right (Real.rpow_pos_of_pos (hs _ ht) _).ne'

theorem curve_recovery
    (hp : OptimalMix Z b p) (hb : 0 < b) (hb' : b < 1)
    (hq : OptimalMix Y c q) (hc : 0 < c) (hc' : c < 1)
    {N : ℕ} (hN : (positiveLevels p ∪ positiveLevels q).card ≤ N)
    {a : ℝ} (ha : 0 < a) (ha' : a * N < 1) :
    (∀ i : ℕ, i < N → valueCurve Z (1-a*((i:ℝ)+1)) = valueCurve Y (1-a*((i:ℝ)+1))) ↔
    (∀ t : ℝ, 0 < t → (levelSet p t).card = (levelSet q t).card ∧
      levelRank Z p t = levelRank Y q t) := by
  let S := positiveLevels p ∪ positiveLevels q
  have ht (t) (h : t ∈ S) : 0 < t := (mem_union.mp h).elim
    (fun h => (mem_filter.mp h).2) (fun h => (mem_filter.mp h).2)
  have hx (i : ℕ) (hi : i < N) : a*((i:ℝ)+1) < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by exact_mod_cast hi : (i:ℝ)+1 ≤ N) ha.le) ha'
  constructor
  · intro h t hpos
    have he (i : ℕ) (hi : i < S.card) :
        ∑ t ∈ S, (((levelSet p t).card:ℝ) - (levelSet q t).card) * t^(a*((i:ℝ)+1)) = 0 := by
      have h' := h i (hi.trans_le hN)
      have hi' := hx i (hi.trans_le hN)
      have hi'' : 0 < a*((i:ℝ)+1) := by positivity
      rw [curve_load hp hb hb' hi'' hi',curve_load hq hc hc' hi'' hi',
        level_expansion hp hi'' (show positiveLevels p ⊆ S from subset_union_left),
        level_expansion hq hi'' (show positiveLevels q ⊆ S from subset_union_right)] at h'
      simp only [sub_mul,sum_sub_distrib,h',sub_self]
    have hm : (levelSet p t).card = (levelSet q t).card := by
      by_cases hst : t ∈ S
      · have hh := moments_unique S ha ht
          (fun u => ((levelSet p u).card:ℝ) - (levelSet q u).card) he t hst
        exact_mod_cast sub_eq_zero.mp hh
      have h₁ : levelSet p t = ∅ := eq_empty_iff_forall_notMem.mpr (fun j hj =>
        hst (mem_union_left _ (mem_filter.mpr
          ⟨mem_image.mpr ⟨j,mem_univ _,(mem_filter.mp hj).2⟩,hpos⟩)))
      have h₂ : levelSet q t = ∅ := eq_empty_iff_forall_notMem.mpr (fun j hj =>
        hst (mem_union_right _ (mem_filter.mpr
          ⟨mem_image.mpr ⟨j,mem_univ _,(mem_filter.mp hj).2⟩,hpos⟩)))
      rw [h₁,h₂,card_empty,card_empty]
    refine ⟨hm,?_⟩
    have hr : (levelRank Z p t:ℝ) = levelRank Y q t := by
      rw [(level_size hp hb hb' t).1,(level_size hq hc hc' t).1,hm]
    exact_mod_cast hr
  · intro h i hi
    have hi' : 0 < a*((i:ℝ)+1) := by positivity
    rw [curve_load hp hb hb' hi' (hx i hi),curve_load hq hc hc' hi' (hx i hi),
      level_expansion hp hi' (show positiveLevels p ⊆ S from subset_union_left),
      level_expansion hq hi' (show positiveLevels q ⊆ S from subset_union_right)]
    exact sum_congr rfl (fun t ht' => by rw [(h t (ht t ht')).1])

theorem sample_count {k : ℕ} (hp : (positiveLevels p).card ≤ k)
    (hq : (positiveLevels q).card ≤ k) :
    (positiveLevels p ∪ positiveLevels q).card ≤ 2*k := by
  have hh := card_union_le (positiveLevels p) (positiveLevels q)
  omega

theorem full_curve
    (hp : OptimalMix Z b p) (hb : 0 < b) (hb' : b < 1)
    (hq : OptimalMix Y c q) (hc : 0 < c) (hc' : c < 1) :
    (∀ a : ℝ, 0 < a → a < 1 → valueCurve Z a = valueCurve Y a) ↔
    (∀ t : ℝ, 0 < t → (levelSet p t).card = (levelSet q t).card ∧
      levelRank Z p t = levelRank Y q t) := by
  let S := positiveLevels p ∪ positiveLevels q
  constructor
  · intro h
    let d := ((S.card:ℝ)+1)⁻¹
    have hd : 0 < d := by unfold d;positivity
    have hd' : d * S.card < 1 := by
      unfold d
      exact (inv_mul_lt_one₀ (by positivity)).mpr (by linarith)
    apply (curve_recovery hp hb hb' hq hc hc' (N := S.card) le_rfl hd hd').mp
    intro i hi
    have hi' : (i:ℝ)+1 ≤ S.card := by exact_mod_cast hi
    exact h _ (sub_pos.mpr ((mul_le_mul_of_nonneg_left hi' hd.le).trans_lt hd'))
      (sub_lt_self _ (by positivity))
  intro h a ha ha'
  have hb₁ : 0 < 1-a := sub_pos.mpr ha'
  have hb₂ : 1-a < 1 := sub_lt_self _ ha
  rw [← sub_sub_cancel (1:ℝ) a,curve_load hp hb hb' hb₁ hb₂,curve_load hq hc hc' hb₁ hb₂,
    level_expansion hp hb₁ (show positiveLevels p ⊆ S from subset_union_left),
    level_expansion hq hb₁ (show positiveLevels q ⊆ S from subset_union_right)]
  apply sum_congr rfl
  intro t ht
  have ht' : 0 < t := (mem_union.mp ht).elim
    (fun h => (mem_filter.mp h).2) (fun h => (mem_filter.mp h).2)
  rw [(h t ht').1]

theorem singleton_obstruction {x y : ℝ} {f : Evaluation}
    (hf : SingletonData x y b f) (hs : x+y+b = 1)
    (hl : LocalRules f)
    (hg : 3 / 2 * ((64:ℕ):ℝ) + 1 + excess 64 ≤ bits (f (listTensor (twoBases ℂ 64)))) :
    False := by
  have hw : f (wire (Fin 2)) = (2:ℝ)^(2/3:ℝ) := by simpa using hl.2.2 (Fin 2)
  have hmix : f (wire (Fin 2)) = _ := hf.2.2.2.2.1 _ (mixed_wire (Fin 2))
  rw [hmix, Fintype.card_unit, Fintype.card_fin,
    Nat.cast_one, Nat.cast_ofNat, Real.one_rpow,mul_one,← Real.rpow_add (by norm_num)] at hw
  have hxy := (Real.rpow_right_inj (by norm_num) (by norm_num)).mp hw
  have he : b = 1/3 := by linarith
  subst b
  have hu (k : ℕ) : f (listTensor (twoBases ℂ k)) ≤
      ((Fintype.card (Word k ⊕ Word k):ℝ) * Fintype.card (Word k ⊕ Word k) *
        Fintype.card (Word k)) ^ (1/3:ℝ) := by
    let Z := twoBases ℂ k
    have hm := (column_minimum (by norm_num) (by norm_num) (by linarith) hf Z).2.1
    obtain ⟨u,⟨p,hp,rfl⟩,hh⟩ := hm.1
    have ho : OptimalMix Z (1/3) p := ⟨hp,by
      intro v hv
      rw [hh]
      exact hm.2 ⟨v,hv,rfl⟩⟩
    have hne : Nonempty (Word k ⊕ Word k) :=
      Fintype.card_pos_iff.mp (by rw [Fintype.card_sum,card_word];positivity)
    have hr : colRank Z univ ≤ Fintype.card (Word k) := Matrix.rank_le_card_height _
    rw [← hh,Real.mul_rpow (by positivity) (by positivity),← sq,
      ← Real.rpow_natCast_mul (by positivity)]
    apply le_trans (dense_dimension ho (by norm_num) (by norm_num)).1
    rw [show (1:ℝ) - 1/3 = ((2:ℕ):ℝ) * (1/3) by norm_num]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hr) (by norm_num)) (by positivity)
  have hp := twoBases_positive hl.1 hl.2.2 64
  have hv := two_bases_dimension 64 (hu 64) hp
  linarith [excess64_bound]

theorem no_singleton_extension {x y : ℝ} {f : Evaluation}
    (hf : SingletonData x y b f) (hs : x+y+b = 1) : ¬ Planar f :=
  fun h => singleton_obstruction hf hs h.1 (planar_excess h (by decide))

theorem no_singleton_plane {x y : ℝ} {f : Evaluation}
    (hf : SingletonData x y b f) (hs : x+y+b = 1) : ¬ Network.Ordinary f :=
  fun h => singleton_obstruction hf hs (Network.ordinary_rules h).1
    (Network.ordinary_excess_of h (by decide))

theorem quantum_not_ordinary {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hb : 0 < b) (hb' : b < 1) (hxy : x+y = 1-b) :
    ¬ Network.Ordinary (CVZ.quantum x y b) :=
  no_singleton_plane (CVZ.singleton_data hx hy hb hb' hxy) (by linarith)

theorem quantum_uniform {r m : ℕ} (hr : 0 < r) (hrm : r ≤ m)
    {A : Matrix (Fin r) (Fin m) ℂ} (ha : Uniform A) :
    bits (CVZ.quantum (1/3) (1/3) (1/3) (columns A)) = baseline r m :=
  quantum_benchmark hr hrm CVZ.equal_weight_data
    (copying_input (quantum_local CVZ.equal_weight_data) CVZ.equal_weight_data.2.2.1) ha

theorem quantum_uniform_no_gap {r m : ℕ} (hr : 0 < r) (hrm : r ≤ m)
    {A B : Matrix (Fin r) (Fin m) ℂ} (ha : Uniform A) (hb : Uniform B) :
    bits (CVZ.quantum (1/3) (1/3) (1/3) (columns A)) =
    bits (CVZ.quantum (1/3) (1/3) (1/3) (columns B)) :=
  quantum_no_gap hr hrm CVZ.equal_weight_data ha hb

end ATG.A
