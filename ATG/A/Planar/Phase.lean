module

public import ATG.A.Planar.Copy

/-! Two pairs of matching labels. Copying to a common site allows a
joint change of weights. When both wires pass through that site any
nowhere-zero change of weight is reversible at no cost. -/

@[expose] public section
noncomputable section
namespace ATG.A.Network

open Shape Finset
open scoped Matrix

abbrev Quad (I : Type) := (I × I) × (I × I)
def corners {I : Type} [Fintype I] (a b c d : Point) : Shape (Quad I) :=
  (leg a ⊠ₛ leg b) ⊠ₛ (leg c ⊠ₛ leg d)
def phase {I : Type} [DecidableEq I] (M : Matrix I I ℂ) : Quad I → ℂ :=
  fun z => if z.1.1 = z.1.2 ∧ z.2.1 = z.2.2 then M z.1.1 z.2.1 else 0

variable {I : Type} [Fintype I] [DecidableEq I]

def charge (H : NetworkValue) (M : Matrix I I ℂ) (a b c d : Point) : ℝ :=
  H.val (corners a b c d) (phase M)

theorem charge_nonneg (H : NetworkValue) (M : Matrix I I ℂ) (a b c d : Point) :
    0 ≤ charge H M a b c d := H.nonneg _ _

theorem transpose (H : NetworkValue) (M : Matrix I I ℂ) (a b c d : Point) :
    charge H Mᵀ c d a b = charge H M a b c d := by
  unfold charge
  apply H.relabel _ _ _ _ (Equiv.prodComm _ _)
  · intro p x y
    exact and_comm
  · intro y
    simp [phase, and_comm]

variable [Nonempty I]

theorem shift_one (H : NetworkValue) (M : Matrix I I ℂ) (a b c d p : Point) :
    charge H M p b c d ≤ charge H M a b c d *
      (Fintype.card I : ℝ) ^ (semi a b p - length a b) := by
  let s : Shape (Quad I) := corners a b c d
  let t : Shape (Quad I) := corners p b c d
  have h := copy_shift H p (phase M) (s := s) (a := a) (b := b)
    (h := fun x => x.1.1) (l := fun x => x.1.2)
    (fun _ _ h => h.1.1 rfl) (fun _ _ h => h.1.2 rfl)
    (fun x h => by unfold phase at h; split at h <;> tauto)
  refine le_trans ?_ h
  let read : Quad I × I → Quad I := fun x => ((x.2,x.1.1.2),x.1.2)
  have hk : Local (s ⊠ₛ leg p) t (fun y x => delta y (read x)) := by
    refine (local_delta t).pre read id ?_ (fun _ _ _ h => h)
    exact fun _ _ _ hx => ⟨⟨hx.2,hx.1.1.2⟩,hx.1.2⟩
  refine H.mono _ _ hk ?_
  rintro ⟨⟨x,y⟩,u,v⟩
  simp only [Fintype.sum_prod_type, tagged, mul_ite, mul_zero, Fintype.sum_ite_eq',
    read]
  simp [phase,delta,Prod.ext_iff,ite_mul,ite_and]
  grind

theorem shift_both (H : NetworkValue) (M : Matrix I I ℂ) (a b c d p r : Point) :
    charge H M p b r d ≤ charge H M a b c d *
      (Fintype.card I : ℝ) ^ (semi a b p - length a b + (semi c d r - length c d)) := by
  have hh := shift_one H Mᵀ c d p b r
  rw [transpose,transpose] at hh
  rw [Real.rpow_add (by positivity), ← mul_assoc]
  exact hh.trans (mul_le_mul_of_nonneg_right (shift_one H M a b c d p) (by positivity))

theorem reweight (H : NetworkValue) (M : Matrix I I ℂ) (w : I → I → ℂ)
    (a b c d o : Point) :
    charge H (Matrix.of fun i j => w i j * M i j) a b c d ≤ charge H M a b c d *
      (Fintype.card I : ℝ) ^ (semi a b o - length a b + (semi c d o - length c d)) := by
  let s : Shape (Quad I) := corners a b c d
  let U := tagged (phase M) (fun x => x.1.1)
  let V := tagged U (fun x => x.1.2.1)
  let t := s ⊠ₛ (leg o : Shape I)
  have h₁ : H.val t U ≤ charge H M a b c d *
      (Fintype.card I : ℝ) ^ (semi a b o - length a b) :=
    copy_shift H o (phase M) (s := s) (a := a) (b := b)
      (h := fun x => x.1.1) (l := fun x => x.1.2)
      (fun _ _ h => h.1.1 rfl) (fun _ _ h => h.1.2 rfl)
      (fun x h => by unfold phase at h; split at h <;> tauto)
  have h₂ := copy_shift H o U (s := t) (a := c) (b := d)
    (h := fun x => x.1.2.1) (l := fun x => x.1.2.2)
    (fun _ _ h => h.1.2.1 rfl) (fun _ _ h => h.1.2.2 rfl)
    (fun x h => by simp only [U,tagged,phase] at h; split_ifs at h <;> tauto)
  rw [Real.rpow_add (by positivity), ← mul_assoc]
  refine le_trans ?_ (h₂.trans (mul_le_mul_of_nonneg_right h₁ (by positivity)))
  have hk : Local (t ⊠ₛ leg o) s (fun y x => delta y x.1.1 * w x.1.2 x.2) := by
    refine ((local_delta s).pre (s' := (t ⊠ₛ leg o : Shape ((Quad I × I) × I))) (t' := s)
      (fun x => x.1.1) id (fun _ _ _ h => h.1.1) (fun _ _ _ h => h)).mul ?_
    exact .single o _ (fun _ _ _ _ _ hx => by rw [hx.1.2 rfl,hx.2 rfl])
  refine H.mono V _ hk ?_
  intro y
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp [V,U,tagged,phase,delta,ite_mul,mul_ite, Fintype.sum_prod_type, Prod.ext_iff, ite_and]
  grind

theorem plain (H : NetworkValue) (a b c d : Point) :
    charge H (Matrix.of fun _ _ : I => (1:ℂ)) a b c d =
      (Fintype.card I : ℝ) ^ (length a b + length c d) := by
  have he : phase (Matrix.of fun _ _ : I => (1:ℂ)) = pairArray (wireArray I) (wireArray I) := by
    funext y
    simp [pairArray,wireArray,delta,phase,ite_and,mul_ite]
    grind
  unfold charge corners
  rw [he, H.product, H.wire, H.wire, Real.rpow_add (by positivity)]

theorem upper (H : NetworkValue) (M : Matrix I I ℂ) (a b c d o : Point) :
    charge H M a b c d ≤ (Fintype.card I : ℝ) ^ (semi a b o + semi c d o) := by
  have h := reweight H (Matrix.of fun _ _ : I => 1) (fun i j => M i j) a b c d o
  rw [plain, ← Real.rpow_add (by positivity),
    show length a b + length c d + (semi a b o - length a b + (semi c d o - length c d)) =
      semi a b o + semi c d o by ring] at h
  simp only [Matrix.of_apply, mul_one] at h
  exact h

theorem crossing (H : NetworkValue) {M : Matrix I I ℂ} (hm : ∀ i j, M i j ≠ 0)
    (a b c d o : Point) (hab : semi a b o = length a b) (hcd : semi c d o = length c d) :
    charge H M a b c d = (Fintype.card I : ℝ) ^ (length a b + length c d) := by
  have h := reweight H M (fun i j => (M i j)⁻¹) a b c d o
  have hu := upper H M a b c d o
  rw [hab,hcd] at hu
  have he : Matrix.of (fun i j => (M i j)⁻¹ * M i j) = Matrix.of (fun _ _ : I => (1:ℂ)) := by
    ext i j
    exact inv_mul_cancel₀ (hm i j)
  rw [he, plain, hab,hcd,sub_self,sub_self,add_zero,Real.rpow_zero,mul_one] at h
  exact le_antisymm hu h

end ATG.A.Network
