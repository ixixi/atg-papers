module

public import ATG.A.Density

/-! Rank test for the Kronecker quiver with arrows x ↦ x j • z j.
The density estimate works for arbitrary subspaces of the remaining
label space at each stage of the principal partition. -/

@[expose] public section
noncomputable section
namespace ATG.A
open Finset Module

variable {E K : Type}

/-- The union of the supports of vectors in the source subspace. -/
def labelSupport [Fintype E] (U : Submodule ℂ (E → ℂ)) : Finset E := by
  classical
  exact univ.filter fun j => ∃ x ∈ U, x j ≠ 0

theorem mem_labelSupport [Fintype E] {U : Submodule ℂ (E → ℂ)} {j : E} :
    j ∈ labelSupport U ↔ ∃ x ∈ U, x j ≠ 0 := by
  classical
  simp [labelSupport]

def onLabels (S : Finset E) : Submodule ℂ (E → ℂ) where
  carrier := {x | ∀ j, j ∉ S → x j = 0}
  zero_mem' _ _ := rfl
  add_mem' hx hy j hj := by simp [hx _ hj,hy _ hj]
  smul_mem' c _ hx j hj := by simp [hx _ hj]

theorem onLabels_iff [Fintype E] {U : Submodule ℂ (E → ℂ)} {S : Finset E} :
    U ≤ onLabels S ↔ labelSupport U ⊆ S := by
  constructor
  · intro h j hj
    obtain ⟨x,hx,hxj⟩ := mem_labelSupport.mp hj
    exact by_contra fun hnot => hxj (h hx j hnot)
  · intro h x hx j hj
    exact by_contra fun hn => hj (h (mem_labelSupport.mpr ⟨x,hx,hn⟩))

theorem support_onLabels [Fintype E] (S : Finset E) :
    labelSupport (onLabels S) = S := by
  classical
  refine Subset.antisymm (onLabels_iff.mp le_rfl) ?_
  intro j hj
  refine mem_labelSupport.mpr ⟨fun k => if k = j then 1 else 0, ?_,by simp⟩
  intro k hk
  exact ite_eq_right (ne_of_mem_of_not_mem hj hk).symm

theorem dim_onLabels (S : Finset E) : finrank ℂ (onLabels S) = S.card := by
  classical
  let f : onLabels S →ₗ[ℂ] (S → ℂ) :=
    LinearMap.pi (fun j : S => (LinearMap.proj j.val).comp (onLabels S).subtype)
  have hf : Function.Bijective f := by
    constructor
    · intro x y h
      apply Subtype.ext
      funext j
      by_cases hj : j ∈ S
      · exact congrFun h ⟨j,hj⟩
      · exact (x.property j hj).trans (y.property j hj).symm
    · intro y
      refine ⟨⟨fun j => if h : j ∈ S then y ⟨j,h⟩ else 0, fun j hj => dite_eq_right hj⟩,?_⟩
      funext j
      exact dite_eq_left j.property
  simpa only [finrank_pi,Fintype.card_coe] using (LinearEquiv.ofBijective f hf).finrank_eq

def columnSpace (Z : Matrix K E ℂ) (S : Finset E) : Submodule ℂ (K → ℂ) :=
  Submodule.span ℂ (Z.col '' (S : Set E))

def arrowSpan (Z : Matrix K E ℂ) (U : Submodule ℂ (E → ℂ)) : Submodule ℂ (K → ℂ) :=
  Submodule.span ℂ {y | ∃ x ∈ U, ∃ j : E, y = x j • Z.col j}

theorem arrowSpan_eq [Fintype E] (Z : Matrix K E ℂ) (U : Submodule ℂ (E → ℂ)) :
    arrowSpan Z U = columnSpace Z (labelSupport U) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,j,rfl⟩
    by_cases h : x j = 0
    · simp [h]
    apply Submodule.smul_mem
    exact Submodule.subset_span ⟨j,mem_labelSupport.mpr ⟨x,hx,h⟩,rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,hj,rfl⟩
    obtain ⟨x,hx,h⟩ := mem_labelSupport.mp hj
    exact ((arrowSpan Z U).smul_mem_iff h).mp (Submodule.subset_span ⟨x,hx,j,rfl⟩)

variable [Fintype E] [DecidableEq E] [Fintype K]

omit [Fintype E] [DecidableEq E] [Fintype K] in
theorem columnSpace_dim (Z : Matrix K E ℂ) (S : Finset E) :
    finrank ℂ (columnSpace Z S) = colRank Z S := by
  have he : Z.col '' (S : Set E) =
      Set.range (Z.submatrix id (Subtype.val : S → E)).col := by
    ext y
    exact ⟨fun ⟨j,hj,h⟩ => ⟨⟨j,hj⟩,h⟩,fun ⟨j,h⟩ => ⟨j,j.property,h⟩⟩
  rw [columnSpace, he, colRank]
  exact Matrix.cRank_toNat_eq_rank _

def imageRank (Z : Matrix K E ℂ) (P : Finset E) (U : Submodule ℂ (E → ℂ)) : ℕ :=
  finrank ℂ ((arrowSpan Z U).map (columnSpace Z P).mkQ)

theorem imageRank_add (Z : Matrix K E ℂ) (P : Finset E) (U : Submodule ℂ (E → ℂ)) :
    imageRank Z P U + colRank Z P = colRank Z (P ∪ labelSupport U) := by
  let V := columnSpace Z P
  let W := arrowSpan Z U
  have hr := (V.mkQ.domRestrict W).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict, Submodule.ker_mkQ,
      (Submodule.equivSubtypeMap W (Submodule.comap W.subtype V)).finrank_eq,
      Submodule.map_comap_subtype] at hr
  have he : columnSpace Z (P ∪ labelSupport U) = W ⊔ V := by
    dsimp [W,V]
    rw [arrowSpan_eq, sup_comm]
    simp only [columnSpace,coe_union,Set.image_union,Submodule.span_union]
  rw [← columnSpace_dim, ← columnSpace_dim,he]
  change finrank ℂ (W.map V.mkQ) + finrank ℂ V = _
  have hd := W.finrank_sup_add_finrank_inf_eq V
  omega

omit [Fintype K] in
theorem label_arrow (Z : Matrix K E ℂ) (j : E) (x : E → ℂ) :
    (fun k => ∑ i, x i * listTensor Z i j k) = x j • Z.col j := by
  funext k
  simp [listTensor,mul_ite,Matrix.col]

variable {Z : Matrix K E ℂ} {p : Finset E → ℝ} {b t : ℝ}

/-- At a positive level, all subspaces of the remaining source satisfy
the rank estimate. Equality requires a coordinate subspace in that level. -/
theorem remaining_rank (hp : OptimalMix Z b p) (hb : 0 < b) (hb' : b < 1)
    (ht : 0 < t) (U : Submodule ℂ (E → ℂ))
    (hu : ∀ j ∈ labelSupport U, t ≤ loadAt p j) :
    t * (finrank ℂ U : ℝ) ≤ imageRank Z (belowSet p t) U ∧
    (t * (finrank ℂ U : ℝ) = imageRank Z (belowSet p t) U →
      U = onLabels (labelSupport U) ∧ U ≤ onLabels (levelSet p t)) := by
  have hs := density_step hp hb hb' t (labelSupport U) hu
  have he := imageRank_add Z (belowSet p t) U
  have hr : (imageRank Z (belowSet p t) U : ℝ) =
      (colRank Z (belowSet p t ∪ labelSupport U) : ℝ) - colRank Z (belowSet p t) :=
    eq_sub_iff_add_eq.mpr (by exact_mod_cast he)
  have hU : U ≤ onLabels (labelSupport U) := onLabels_iff.mpr (Subset.refl _)
  have hd : (finrank ℂ U : ℝ) ≤ (labelSupport U).card := by
    have h := Submodule.finrank_mono hU
    rw [dim_onLabels] at h
    exact_mod_cast h
  have ha := mul_le_mul_of_nonneg_left hd ht.le
  rw [hr]
  refine ⟨ha.trans (by rw [mul_comm]; exact hs.1),fun h => ?_⟩
  have heq : (labelSupport U).card * t =
      (colRank Z (belowSet p t ∪ labelSupport U) : ℝ) - colRank Z (belowSet p t) :=
    le_antisymm hs.1 (by rw [mul_comm,← h];exact ha)
  refine ⟨Submodule.eq_of_le_of_finrank_eq hU ?_,onLabels_iff.mpr (hs.2 heq)⟩
  rw [dim_onLabels]
  have := mul_left_cancel₀ ht.ne' (h.trans ((mul_comm _ _).trans heq).symm)
  exact_mod_cast this

/-- On the full level, the dimension pair is the principal block pair
and the lower bound on the image dimension is exact. -/
theorem level_pair (hp : OptimalMix Z b p) (hb : 0 < b) (hb' : b < 1) (t : ℝ) :
    finrank ℂ (onLabels (levelSet p t)) = (levelSet p t).card ∧
    imageRank Z (belowSet p t) (onLabels (levelSet p t)) = levelRank Z p t ∧
    t * (finrank ℂ (onLabels (levelSet p t)) : ℝ) =
      imageRank Z (belowSet p t) (onLabels (levelSet p t)) := by
  have h := imageRank_add Z (belowSet p t) (onLabels (levelSet p t))
  rw [support_onLabels,show belowSet p t ∪ levelSet p t = throughSet p t by
    ext; simp [belowSet,levelSet,throughSet,le_iff_lt_or_eq]] at h
  have hr : imageRank Z (belowSet p t) (onLabels (levelSet p t)) = levelRank Z p t := by
    rw [levelRank, ← h, Nat.add_sub_cancel]
  refine ⟨dim_onLabels _,hr,?_⟩
  rw [dim_onLabels,hr,(level_size hp hb hb' t).1,mul_comm]

theorem largest_equal_subspace (hp : OptimalMix Z b p) (hb : 0 < b) (hb' : b < 1)
    (ht : 0 < t) :
    IsGreatest {U : Submodule ℂ (E → ℂ) |
      (∀ j ∈ labelSupport U, t ≤ loadAt p j) ∧
      t * (finrank ℂ U : ℝ) = imageRank Z (belowSet p t) U}
      (onLabels (levelSet p t)) := by
  refine ⟨⟨?_,(level_pair hp hb hb' t).2.2⟩,?_⟩
  · rw [support_onLabels]
    exact fun j hj => (mem_filter.mp hj).2.ge
  · intro U hU
    exact ((remaining_rank hp hb hb' ht U hU.1).2 hU.2).2

theorem level_slope (hp : OptimalMix Z b p) (hb : 0 < b) (hb' : b < 1)
    (ht : 0 < t) (hne : (levelSet p t).Nonempty) :
    0 < levelRank Z p t ∧ (levelSet p t).card / (levelRank Z p t : ℝ) = 1 / t := by
  have hm : 0 < ((levelSet p t).card : ℝ) := by exact_mod_cast card_pos.mpr hne
  have he := (level_size hp hb hb' t).1
  have hr : 0 < (levelRank Z p t : ℝ) := he.symm ▸ mul_pos hm ht
  refine ⟨by exact_mod_cast hr, ?_⟩
  rw [he]
  field_simp

theorem decreasing_slopes (hp : OptimalMix Z b p) (hb : 0 < b) (hb' : b < 1)
    {s : ℝ} (hs : 0 < s) (hst : s < t)
    (hne : (levelSet p s).Nonempty) (hne' : (levelSet p t).Nonempty) :
    (levelSet p t).card / (levelRank Z p t : ℝ) <
      (levelSet p s).card / (levelRank Z p s : ℝ) := by
  rw [(level_slope hp hb hb' (hs.trans hst) hne').2,(level_slope hp hb hb' hs hne).2]
  exact one_div_lt_one_div_of_lt hs hst

omit [DecidableEq E] [Fintype K] in
/-- In particular, the coordinate prefixes are sent into the corresponding
column spans, and their images generate those spans. -/
theorem coordinate_images (Z : Matrix K E ℂ) (S : Finset E) :
    arrowSpan Z (onLabels S) = columnSpace Z S := by
  rw [arrowSpan_eq,support_onLabels]

/-- The subspace test for semistability, in dimensions without division. -/
theorem semistable_level (hp : OptimalMix Z b p) (hb : 0 < b) (hb' : b < 1)
    (ht : 0 < t) (U : Submodule ℂ (E → ℂ)) (hu : U ≤ onLabels (levelSet p t)) :
    (levelRank Z p t : ℝ) * finrank ℂ U ≤
      (levelSet p t).card * (imageRank Z (belowSet p t) U : ℝ) := by
  have hs : ∀ j ∈ labelSupport U, t ≤ loadAt p j :=
    fun j hj => (mem_filter.mp (onLabels_iff.mp hu hj)).2.ge
  rw [(level_size hp hb hb' t).1, mul_assoc]
  exact mul_le_mul_of_nonneg_left (remaining_rank hp hb hb' ht U hs).1 (by positivity)

end ATG.A
