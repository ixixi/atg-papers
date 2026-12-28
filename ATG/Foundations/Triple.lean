module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Fintype.Sum

/-! Local maps and direct sums for three indexed complex vector spaces. -/

@[expose] public section

noncomputable section

namespace ATG

abbrev Triple (I J K : Type) := I → J → K → ℂ

variable {I J K I' J' K' : Type}

/-- Independent matrices on the three factors. The first index of each
matrix is an output coordinate. -/
def localImage [Fintype I] [Fintype J] [Fintype K]
    (a : I' → I → ℂ) (b : J' → J → ℂ) (c : K' → K → ℂ) (X : Triple I J K) :
    Triple I' J' K' :=
  fun i j k => ∑ x, a i x * ∑ y, b j y * ∑ z, c k z * X x y z

def blockSum (X : Triple I J K) (Y : Triple I' J' K') :
    Triple (I ⊕ I') (J ⊕ J') (K ⊕ K')
  | .inl i, .inl j, .inl k => X i j k
  | .inr i, .inr j, .inr k => Y i j k
  | _, _, _ => 0

def delta [DecidableEq I] (i x : I) : ℂ := if i = x then 1 else 0

def foldLeg [DecidableEq I] (i : I) (x : I ⊕ I) : ℂ :=
  match x with
  | .inl j => delta i j
  | .inr j => delta i j

/-- The triangle argument needs only two laws on all finite triples.
No existence or extension to other placements is asserted here. -/
abbrev Evaluation := ∀ {I J K : Type} [Fintype I] [Fintype J] [Fintype K], Triple I J K → ℝ

def MonotoneLocal (f : Evaluation) : Prop :=
  ∀ {I J K I' J' K' : Type} [Fintype I] [Fintype J] [Fintype K]
    [Fintype I'] [Fintype J'] [Fintype K']
    (a : I' → I → ℂ) (b : J' → J → ℂ) (c : K' → K → ℂ) (X : Triple I J K),
    f (localImage a b c X) ≤ f X

def AdditiveBlocks (f : Evaluation) : Prop :=
  ∀ {I J K I' J' K' : Type} [Fintype I] [Fintype J] [Fintype K]
    [Fintype I'] [Fintype J'] [Fintype K'] (X : Triple I J K) (Y : Triple I' J' K'),
    f (blockSum X Y) = f X + f Y

variable [Fintype I] [Fintype J] [Fintype K]

theorem fold_blockSum [DecidableEq I] [DecidableEq J] [DecidableEq K]
    (X Y : Triple I J K) : localImage foldLeg foldLeg foldLeg (blockSum X Y) = X + Y := by
  funext i j k
  simp [localImage, Fintype.sum_sum_type, foldLeg, delta, blockSum, ite_mul]

theorem image_scale [DecidableEq I] [DecidableEq J] [DecidableEq K]
    (s : ℂ) (X : Triple I J K) :
    localImage (fun i x => s * delta i x) delta delta X = s • X := by
  funext i j k
  simp [localImage, delta, ite_mul, mul_ite]

theorem ordinary_add_le {f : Evaluation} (hm : MonotoneLocal f) (ha : AdditiveBlocks f)
    (X Y : Triple I J K) : f (X + Y) ≤ f X + f Y := by
  classical
  rw [← fold_blockSum X Y, ← ha X Y]
  exact hm _ _ _ _

theorem scale_eq {f : Evaluation} (hm : MonotoneLocal f)
    (X : Triple I J K) {s : ℂ} (hs : s ≠ 0) : f (s • X) = f X := by
  classical
  have h (t : ℂ) (Y : Triple I J K) : f (t • Y) ≤ f Y := by
    rw [← image_scale t Y]
    exact hm _ _ _ _
  exact le_antisymm (h s X) (by simpa [hs] using h s⁻¹ (s • X))

theorem pencil_estimate {f : Evaluation} (hm : MonotoneLocal f) (ha : AdditiveBlocks f)
    (X Y : Triple I J K) {s : ℂ} (hs : s ≠ 0) :
    f Y - f X ≤ f (X + s • Y) ∧ f (X + s • Y) ≤ f Y + f X := by
  constructor
  · have h := ordinary_add_le hm ha (X + s • Y) ((-1 : ℂ) • X)
    rw [scale_eq hm X (by norm_num : (-1 : ℂ) ≠ 0), neg_one_smul,
      add_right_comm, add_neg_cancel, zero_add, scale_eq hm Y hs] at h
    exact sub_le_iff_le_add.mpr h
  · rw [add_comm (f Y), ← scale_eq hm Y hs]
    exact ordinary_add_le hm ha _ _

end ATG
