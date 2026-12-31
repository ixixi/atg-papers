module

public import ATG.A.CVZ.Variation

/-! An entropy-maximizing law on a labelled list furnishes a logarithmic
cover in its original coordinates. -/

@[expose] public section
noncomputable section
namespace ATG.A.CVZ
open Finset Real Filter Topology

variable {E : Type} [Fintype E] [DecidableEq E] {P : Matrix E E ℝ}
  {W : Matrix E E ℂ} {x y b : ℝ}

structure OnList (W : Matrix E E ℂ) (P : Matrix E E ℝ) : Prop where
  pos : ∀ i j, 0 ≤ P i j
  total : ∑ i, ∑ j, P i j = 1
  vanish : ∀ i j, W i j = 0 → P i j = 0

omit [DecidableEq E] in
theorem OnList.rows (h : OnList W P) : Prob (rowSum P) :=
  ⟨fun _ => sum_nonneg fun _ _ => h.pos _ _,h.total⟩

omit [DecidableEq E] in
theorem OnList.cols (h : OnList W P) : Prob (colSum P) :=
  ⟨fun _ => sum_nonneg fun _ _ => h.pos _ _,by unfold colSum; rw [sum_comm,h.total]⟩

omit [DecidableEq E] in
theorem OnList.one (h : OnList W P) (i j) : P i j ≤ 1 :=
  (single_le_sum (s := univ) (fun j _ => h.pos i j) (mem_univ j)).trans (h.rows.one i)

omit [DecidableEq E] in
theorem compact_onList (W : Matrix E E ℂ) : IsCompact {P | OnList W P} := by
  classical
  let D := Set.univ.pi (fun _ : E => Set.univ.pi (fun _ : E => Set.Icc (0 : ℝ) 1))
  have HD : IsCompact D := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have HD' : IsCompact {P : Matrix E E ℝ | P ∈ D} := HD
  refine HD'.of_isClosed_subset ?_ (fun P h i _ j _ => ⟨h.pos i j,h.one i j⟩)
  have he : {P | OnList W P} =
      {P : Matrix E E ℝ | ∀ i j, 0 ≤ P i j} ∩ {P | ∑ i, ∑ j, P i j = 1} ∩
        {P | ∀ i j, W i j = 0 → P i j = 0} := by
    ext P
    exact ⟨fun h => ⟨⟨h.pos,h.total⟩,h.vanish⟩,fun h => ⟨h.1.1,h.1.2,h.2⟩⟩
  rw [he]
  simp only [Set.ofPred_forall]
  refine IsClosed.inter (IsClosed.inter ?_ (isClosed_eq (by fun_prop) continuous_const)) ?_
  · exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_le continuous_const
      (continuous_apply_apply i j)
  exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
    isClosed_eq (by fun_prop) continuous_const

theorem atom_law {i j} (hij : W i j ≠ 0) :
    OnList W (Matrix.of fun l m => point i l * point j m) := by
  constructor
  · intro l m
    simp only [Matrix.of_apply,point]
    split <;> split <;> norm_num
  · simp [point]
  · intro l m hm
    by_cases h : i = l
    · subst l
      have h' : j ≠ m := by rintro rfl; contradiction
      simp [point,h']
    simp [point,h]

def transfer (P : Matrix E E ℝ) (i j : E) (t : ℝ) : Matrix E E ℝ :=
  Matrix.of fun l m => segment (P l m) (point i l * point j m) t

theorem row_transfer (P : Matrix E E ℝ) (i j : E) (t : ℝ) :
    rowSum (transfer P i j t) = towards (rowSum P) i t := by
  funext l
  simp [rowSum,transfer,segment,towards,sum_add_distrib,← mul_sum,sum_sub_distrib,point]

theorem col_transfer (P : Matrix E E ℝ) (i j : E) (t : ℝ) :
    colSum (transfer P i j t) = towards (colSum P) j t := by
  funext m
  simp [colSum,transfer,segment,towards,sum_add_distrib,← mul_sum,sum_sub_distrib,point]

theorem transfer_law (h : OnList W P) {i j} (hij : W i j ≠ 0) {t : ℝ} (ht : 0 ≤ t)
    (ht' : t ≤ 1) : OnList W (transfer P i j t) := by
  have ha := atom_law hij
  constructor
  · intro l m
    have hb : 0 ≤ point i l * point j m := ha.pos l m
    simp only [transfer,Matrix.of_apply,segment]
    nlinarith [mul_nonneg ht hb,mul_nonneg (sub_nonneg.mpr ht') (h.pos l m)]
  · change ∑ i, rowSum (transfer P _ _ t) i = 1
    rw [row_transfer]
    simp [towards,segment,sum_add_distrib,← mul_sum,sum_sub_distrib,point,h.rows.total]
  · intro l m hm
    have hb : point i l * point j m = 0 := ha.vanish l m hm
    simp [transfer,segment,hb,h.vanish l m hm]

def listScore (a b : ℝ) (P : Matrix E E ℝ) := a*entropyNat (colSum P) + b*entropyNat (rowSum P)

theorem best_law (a b : ℝ) (hn : listTensor W ≠ 0) :
    ∃ P, OnList W P ∧ ∀ Q, OnList W Q → listScore a b Q ≤ listScore a b P := by
  obtain ⟨i,j,hij⟩ : ∃ i j, W i j ≠ 0 := by
    by_contra! h
    exact hn (by funext i j k; simp [listTensor,h])
  have hc : Continuous (listScore (E := E) a b) := by
    unfold listScore entropyNat colSum rowSum
    refine Continuous.add (continuous_const.mul (Continuous.neg ?_))
      (continuous_const.mul (Continuous.neg ?_))
    · exact continuous_finsetSum _ fun _ _ => continuous_mul_log.comp (by fun_prop)
    · exact continuous_finsetSum _ fun _ _ => continuous_mul_log.comp (by fun_prop)
  obtain ⟨P,hP,h⟩ := (compact_onList W).exists_isMaxOn ⟨_,atom_law hij⟩ hc.continuousOn
  exact ⟨P,hP,fun _ hQ => h hQ⟩

theorem support_variation {a : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : OnList W P)
    (hmax : ∀ Q, OnList W Q → listScore a b Q ≤ listScore a b P)
    {i j : E} (hij : W i j ≠ 0) (M : ℝ) :
    a * cost M (colSum P j) + b * cost M (rowSum P i) ≤ listScore a b P := by
  have hd := ((test_deriv M h.cols j).const_mul a).add ((test_deriv M h.rows i).const_mul b)
  have hl := nonpos_right hd (by
    filter_upwards [test_le M (colSum P) j, test_le M (rowSum P) i,
      self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (zero_lt_one' ℝ))]
      with t hc hr ht ht'
    have hm := hmax _ (transfer_law h hij (show 0 < t from ht).le (show t < 1 from ht').le)
    rw [listScore,col_transfer,row_transfer] at hm
    simp only [Pi.add_apply,test_zero]
    exact (add_le_add (mul_le_mul_of_nonneg_left hc ha) (mul_le_mul_of_nonneg_left hr hb)).trans hm)
  unfold listScore
  linarith

omit [DecidableEq E] in
theorem cost_nonneg {p : E → ℝ} (hp : Prob p) {M : ℝ} (hm : 0 ≤ M) (i : E) :
    0 ≤ cost M (p i) := by
  unfold cost
  split
  · exact hm
  exact neg_nonneg.mpr (log_nonpos (hp.pos i) (hp.one i))

theorem optimal_cover (ha : 0 < x+y) (hb : 0 < b) (h : OnList W P)
    (hmax : ∀ Q, OnList W Q → listScore (x+y) b Q ≤ listScore (x+y) b P) :
    Cover (listTensor W) x y b (listScore (x+y) b P) (colSum P) (colSum P) (rowSum P) := by
  refine ⟨h.cols,h.cols,h.rows,?_⟩
  intro j l i hn
  by_cases he : j = l
  · subst l
    have hij : W i j ≠ 0 := by simpa [listTensor] using hn
    let L := listScore (x+y) b P
    let M := max 0 (max (L/(x+y)) (L/b)) + 1
    have hM : 0 ≤ M := by unfold M; linarith [le_max_left (0:ℝ) (max (L/(x+y)) (L/b))]
    have hv := support_variation ha.le hb.le h hmax hij M
    have hj : 0 < colSum P j := by
      by_contra! hj
      have hz := le_antisymm hj (h.cols.pos j)
      have he : L/(x+y) < M := (le_max_of_le_right (le_max_left _ _)).trans_lt (lt_add_one _)
      rw [cost, ite_eq_left hz] at hv
      linarith only [hv, (div_lt_iff₀ ha).mp he,
        mul_nonneg hb.le (cost_nonneg h.rows hM i)]
    have hi : 0 < rowSum P i := by
      by_contra! hi
      have hz := le_antisymm hi (h.rows.pos i)
      have he : L/b < M := (le_max_of_le_right (le_max_right _ _)).trans_lt (lt_add_one _)
      rw [show cost M (rowSum P i) = M by simp [cost,hz]] at hv
      linarith only [hv, (div_lt_iff₀ hb).mp he,
        mul_nonneg ha.le (cost_nonneg h.cols hM j)]
    simp only [cost, hj.ne',hi.ne',ite_false] at hv
    exact ⟨hj,hj,hi,by linarith⟩
  · simp [listTensor, he] at hn

end ATG.A.CVZ
