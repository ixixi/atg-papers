module

public import ATG.A.Planar.Triangle
public import ATG.A.Four

/-! Rectangle normalization and the remaining block-sum laws.
The common diagonal is built from one-dimensional summands. -/

@[expose] public section
noncomputable section
namespace ATG.A.Network
open Shape

def left : ℝ := -Real.sqrt 3
def right : ℝ := Real.sqrt 3
def rectShape {I : Type} [Fintype I] : Shape (Quad I) :=
  corners (top left) (ray left 1) (top right) (ray right 1)

def pack {I : Type} (X : Four I) : Quad I → ℂ := fun x => X x.1.1 x.1.2 x.2.1 x.2.2

def rect (H : NetworkValue) : RectangleValue :=
  fun X => (H.val rectShape (pack X)) ^ width⁻¹

def blocks {I J : Type} (X : Four I) (Y : Four J) : Four (I ⊕ J)
  | .inl a, .inl b, .inl c, .inl d => X a b c d
  | .inr a, .inr b, .inr c, .inr d => Y a b c d
  | _, _, _, _ => 0

/-- Direct sums are used only on these three fixed sets of sites. -/
def Spectral (H : NetworkValue) : Prop :=
  AdditiveBlocks (triangle H left) ∧ AdditiveBlocks (triangle H right) ∧
  ∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (X : Four I) (Y : Four J), rect H (blocks X Y) = rect H X + rect H Y

theorem rect_walsh (H : NetworkValue) (k : ℕ) :
    rect H (fourLeg (walsh ℂ k)) = (2:ℝ) ^ (3 * k / width) := by
  change (rectangleCharge H k)^width⁻¹ = _
  rw [rectangle_exact, card_word, Nat.cast_pow, Nat.cast_ofNat,
    ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2), ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
  congr 1
  ring

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

theorem rect_mono (H : NetworkValue) (a b c d : J → I → ℂ) (X : Four I) :
    rect H (fourImage a b c d X) ≤ rect H X := by
  have hk : Local rectShape rectShape (fun (y : Quad J) (x : Quad I) =>
      a y.1.1 x.1.1 * b y.1.2 x.1.2 * c y.2.1 x.2.1 * d y.2.2 x.2.2) := by
    refine .mul (.mul (.mul ?_ ?_) ?_) ?_
    · exact .single (top left) _ fun _ _ _ _ hy hx => by rw [hy.1.1 rfl,hx.1.1 rfl]
    · exact .single (ray left 1) _ fun _ _ _ _ hy hx => by rw [hy.1.2 rfl,hx.1.2 rfl]
    · exact .single (top right) _ fun _ _ _ _ hy hx => by rw [hy.2.1 rfl,hx.2.1 rfl]
    · exact .single (ray right 1) _ fun _ _ _ _ hy hx => by rw [hy.2.2 rfl,hx.2.2 rfl]
  exact Real.rpow_le_rpow (H.nonneg _ _) (H.mono _ _ hk (by
    intro y
    simp [pack,fourImage,Fintype.sum_prod_type,Finset.mul_sum,mul_assoc]))
    (inv_nonneg.mpr width_bounds.1.le)

theorem rect_relabel (H : NetworkValue) (X : Four I) (Y : Four J) (a b c d : J ≃ I)
    (he : ∀ i j u v, Y i j u v = X (a i) (b j) (c u) (d v)) :
    rect H Y = rect H X := by
  simp only [rect]
  congr 1
  refine H.relabel _ _ _ _ (Equiv.prodCongr (Equiv.prodCongr a b) (Equiv.prodCongr c d))
    ?_ (fun _ => he _ _ _ _)
  simp [rectShape,corners,Agree]

def shared (I : Type) [DecidableEq I] : Four I := fourLeg (Matrix.diagonal (fun _ => 1))

theorem rect_one (H : NetworkValue) : rect H (shared Unit) = 1 := by
  have h : H.val rectShape (pack (shared Unit)) =
      H.val (leg center ⊠ₛ leg center) (wireArray Unit) := by
    let e : Quad Unit ≃ Unit × Unit := Fintype.equivOfCardEq (by simp [Quad])
    refine H.relabel _ _ _ _ e ?_ ?_
    · intro p x y
      simp [rectShape,corners,Agree,Subsingleton.elim (x.1.1) (y.1.1)]
    · intro x
      simp [pack,shared,fourLeg,wireArray,delta]
  simp [rect,h,H.wire]

theorem rect_shared (H : NetworkValue) (hs : Spectral H) (I : Type) [Fintype I] [DecidableEq I] :
    rect H (shared I) = (Fintype.card I : ℝ) := by
  generalize hn : Fintype.card I = n
  induction n generalizing I with
  | zero =>
    have : IsEmpty I := Fintype.card_eq_zero_iff.mp hn
    let e : I ⊕ I ≃ I := Equiv.equivOfIsEmpty _ _
    have he := rect_relabel H (shared I) (blocks (shared I) (shared I)) e e e e
      (fun i => isEmptyElim i)
    rw [hs.2.2] at he
    rw [Nat.cast_zero]
    linarith
  | succ n ih =>
    let e : Fin n ⊕ Unit ≃ I := Fintype.equivOfCardEq (by simp [hn])
    have he := rect_relabel H (shared I) (blocks (shared (Fin n)) (shared Unit)) e e e e (by
      rintro (i|i) (j|j) (u|u) (v|v) <;>
        simp [blocks, shared, fourLeg, Matrix.diagonal_apply, e.injective.eq_iff])
    rw [← he, hs.2.2, ih _ (Fintype.card_fin n), rect_one, Nat.cast_succ]

theorem rect_scale (H : NetworkValue) (a b : I → ℂ) :
    rect H (fourLeg (Matrix.diagonal (fun i => a i * b i))) ≤
      rect H (fourLeg (Matrix.diagonal b)) := by
  have he : fourImage (fun i j => a i * delta i j) delta delta delta
      (fourLeg (Matrix.diagonal b)) = fourLeg (Matrix.diagonal (fun i => a i * b i)) := by
    funext i j u v
    simp [fourImage,delta,ite_mul,mul_ite]
    simp [fourLeg,Matrix.diagonal_apply,mul_ite]
  rw [← he]
  exact rect_mono _ _ _ _ _ _

theorem rect_rules (H : NetworkValue) (hs : Spectral H) : FourRules (rect H) := by
  refine ⟨fun a b c d X => rect_mono H a b c d X, ?_, ?_, ?_⟩
  · intro I _ _ X Y
    have he : fourBlocks X Y = blocks X Y := by
      funext a b c d
      cases a <;> cases b <;> cases c <;> cases d <;> rfl
    rw [he]
    exact hs.2.2 _ _
  · intro I _ _ X
    exact rect_relabel H X _ (Equiv.refl _) (Equiv.refl _) (Equiv.sumComm _ _)
      (Equiv.sumComm _ _) (fun _ _ _ _ => rfl)
  · intro I _ _ a ha
    rw [← rect_shared H hs I]
    unfold shared
    exact le_antisymm (by simpa using rect_scale H a (fun _ => 1))
      (by simpa [ha] using rect_scale H (fun i => (a i)⁻¹) a)

end ATG.A.Network
