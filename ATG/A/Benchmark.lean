module

public import ATG.A.Local

/-! A lower bound by cyclic replication and the common-label copying theorem.
The three-site copying inequality and the quantum dimension bound are external inputs. -/

@[expose] public section
noncomputable section
namespace ATG.A
open Matrix

variable {r m : ℕ} {f : Evaluation}

def copied (M : Matrix (Fin r) (Fin r × Fin m) ℂ) :
    Triple (Fin r × Fin m) (Fin r × Fin m) (Fin r × Fin m) :=
  fun i j z => if z.2 = i.2 then listTensor M i j z.1 else 0

/-- The label is the second component in both label factors. -/
def CopyLaw (f : Evaluation) : Prop :=
  ∀ {r m : ℕ}, 0 < m → ∀ M : Matrix (Fin r) (Fin r × Fin m) ℂ,
    f (copied M) ≤ f (listTensor M) * (m : ℝ) ^ (1 / 3 : ℝ)

def cyclicColumns (h : r ≤ m) [NeZero m] (Z : Matrix (Fin r) (Fin m) ℂ) :
    Matrix (Fin r) (Fin r × Fin m) ℂ :=
  Matrix.of fun i x => Z i (Fin.castLE h x.1 + x.2)

def window (h : r ≤ m) [NeZero m] (j : Fin m) : Fin r ↪ Fin m :=
  (Fin.castLEEmb h).trans (Equiv.addRight j).toEmbedding

theorem cyclic_value (h : r ≤ m) [NeZero m] (hf : LocalRules f) (hp : Multiplicative f)
    (Z : Matrix (Fin r) (Fin m) ℂ) :
    f (listTensor (cyclicColumns h Z)) = (r : ℝ) ^ (2 / 3 : ℝ) * f (columns Z) := by
  let e := Equiv.prodShear (Equiv.refl (Fin r)) fun i => Equiv.addLeft (Fin.castLE h i)
  have he := price_relabel hf.1 (grouped (wire (Fin r)) (columns Z))
    (listTensor (cyclicColumns h Z)) e e (Equiv.punitProd _).symm (by
      rintro ⟨x,i⟩ ⟨y,j⟩ z
      by_cases hx : x = y
      · subst y
        simp [e, wire, delta, grouped, columns, listTensor, cyclicColumns]
      · simp [e, wire, delta, grouped, listTensor, hx])
  have hw : f (wire (Fin r)) = (r : ℝ) ^ (2 / 3 : ℝ) := by
    simpa only [Fintype.card_fin] using hf.2.2 (Fin r)
  rw [he, show f (grouped (wire (Fin r)) (columns Z)) =
    f (wire (Fin r)) * f (columns Z) from hp _ _, hw]

theorem cyclic_diagonal (h : r ≤ m) [NeZero m] {Z : Matrix (Fin r) (Fin m) ℂ}
    (hz : Uniform Z) :
    ∃ C : Fin r × Fin m → Fin r × Fin m → ℂ,
      localImage delta delta C (copied (cyclicColumns h Z)) =
        listTensor (1 : Matrix (Fin r × Fin m) (Fin r × Fin m) ℂ) := by
  let B := fun j => Z.submatrix id (window h j)
  have hi (j) : (B j)⁻¹ * B j = 1 := (B j).nonsing_inv_mul (isUnit_iff_ne_zero.mpr (hz _))
  refine ⟨fun x y => if x.2 = y.2 then (B x.2)⁻¹ x.1 y.1 else 0, ?_⟩
  funext ⟨x,i⟩ ⟨y,j⟩ ⟨z,k⟩
  by_cases hxy : (x,i) = (y,j)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxy
    by_cases hk : k = i
    · subst k
      have hh := congrArg (fun M : Matrix (Fin r) (Fin r) ℂ => M z x) (hi i)
      simp only [Matrix.mul_apply, Matrix.one_apply, B, Matrix.submatrix_apply, id_eq] at hh
      simpa [localImage, delta, ite_mul, copied, listTensor, cyclicColumns, mul_ite,
        Fintype.sum_prod_type, Matrix.one_apply, window, B] using hh
    · simp [localImage, delta, ite_mul, copied, listTensor, mul_ite,
        Fintype.sum_prod_type, hk, Ne.symm hk]
  · simp only [localImage, delta, ite_mul, zero_mul, one_mul, Fintype.sum_ite_eq,
      copied, listTensor, ite_eq_right hxy, ite_self, mul_zero, Finset.sum_const_zero]

theorem benchmark_arithmetic {x : ℝ} (hr : 0 < r) (hm : 0 < m)
    (hb : (r : ℝ) * m ≤ (r : ℝ) ^ (2 / 3 : ℝ) * x * (m : ℝ) ^ (1 / 3 : ℝ)) :
    0 < x ∧ baseline r m ≤ bits x := by
  have hp : 0 < x := by
    by_contra! hx
    have hn := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by positivity : (0:ℝ) ≤ (r:ℝ) ^ (2 / 3 : ℝ)) hx)
      (by positivity : (0:ℝ) ≤ (m:ℝ) ^ (1 / 3 : ℝ))
    exact (lt_irrefl (0:ℝ)) (lt_of_lt_of_le (by positivity) (hb.trans hn))
  have hl := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by positivity) hb
  rw [Real.logb_mul (by positivity) (by positivity),
    Real.logb_mul (by positivity) (by positivity), Real.logb_mul (by positivity) hp.ne',
    Real.logb_rpow_eq_mul_logb_of_pos (by positivity),
    Real.logb_rpow_eq_mul_logb_of_pos (by positivity)] at hl
  refine ⟨hp, ?_⟩
  unfold baseline bits
  linarith

theorem uniform_benchmark (hr : 0 < r) (h : r ≤ m) (hf : LocalRules f)
    (hp : Multiplicative f) (hc : CopyLaw f) {Z : Matrix (Fin r) (Fin m) ℂ}
    (hz : Uniform Z) :
    0 < f (columns Z) ∧ baseline r m ≤ bits (f (columns Z)) := by
  have hm := hr.trans_le h
  let : NeZero m := ⟨hm.ne'⟩
  obtain ⟨C,hC⟩ := cyclic_diagonal h hz
  have hu : f (localImage delta delta C (copied (cyclicColumns h Z))) ≤
      f (copied (cyclicColumns h Z)) := hf.1 _ _ _ _
  have hd : f (listTensor (1 : Matrix (Fin r × Fin m) (Fin r × Fin m) ℂ)) =
      (r : ℝ) * m := by simpa using triple_diagonal hf (Fin r × Fin m)
  rw [hC, hd] at hu
  apply benchmark_arithmetic hr hm
  have he : f (listTensor (cyclicColumns h Z)) = (r : ℝ) ^ (2 / 3 : ℝ) * f (columns Z) :=
    cyclic_value h hf hp Z
  rw [← he]
  exact hu.trans (hc hm _)

/-- The dimension bound for the equal-weight singleton quantum functional. -/
def DimensionBound (f : Evaluation) : Prop :=
  ∀ {I J K : Type} [Fintype I] [Fintype J] [Fintype K] (X : Triple I J K),
    f X ≤ ((Fintype.card I : ℝ) * Fintype.card J * Fintype.card K) ^ (1 / 3 : ℝ)

theorem uniform_quantum (hr : 0 < r) (h : r ≤ m) (hf : LocalRules f)
    (hp : Multiplicative f) (hc : CopyLaw f) (hd : DimensionBound f)
    {Z : Matrix (Fin r) (Fin m) ℂ} (hz : Uniform Z) :
    bits (f (columns Z)) = baseline r m := by
  obtain ⟨hx, hl⟩ := uniform_benchmark hr h hf hp hc hz
  have hm := hr.trans_le h
  have hu := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) hx (hd _)
  simp only [Fintype.card_fin] at hu
  rw [Real.logb_rpow_eq_mul_logb_of_pos (by positivity),
    Real.logb_mul (by positivity) (by positivity), Real.logb_mul (by positivity) (by positivity)] at hu
  apply le_antisymm _ hl
  unfold bits baseline
  linarith

theorem uniform_variation (hr : 0 < r) (h : r ≤ m) (hf : LocalRules f)
    (hp : Multiplicative f) (hc : CopyLaw f) {g : Evaluation} (hg : LocalRules g)
    {A B : Matrix (Fin r) (Fin m) ℂ} (ha : Uniform A) (hb : 0 < g (columns B)) :
    bits (g (columns B)) - bits (f (columns A)) ≤ Real.logb 2 ((m:ℝ) / r) / 2 := by
  have hm := hr.trans_le h
  have hl := (uniform_benchmark hr h hf hp hc ha).2
  have hu := list_price_bound hg.1 (triple_diagonal hg) B
  rw [Fintype.card_fin] at hu
  have hh := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) hb hu
  rw [Real.logb_div (by positivity) (by positivity)]
  unfold baseline at hl
  unfold bits at hl ⊢
  linarith

end ATG.A
