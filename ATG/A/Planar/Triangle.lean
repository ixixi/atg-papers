module

public import ATG.A.Planar.Rays

/-! Restricting the common price to a unit equilateral triangle.
The normalized value is the two-thirds power of the raw value. -/

@[expose] public section
noncomputable section
namespace ATG.A.Network
open Shape

variable {I J K L M N : Type} [Fintype I] [Fintype J] [Fintype K]
    [Fintype L] [Fintype M] [Fintype N]

def triShape {I J K : Type} [Fintype I] [Fintype J] [Fintype K] (s : ℝ) : Shape ((I × J) × K) :=
  (leg (top s) ⊠ₛ leg (ray s 1)) ⊠ₛ leg center

def unpack (T : Triple I J K) : (I × J) × K → ℂ := fun x => T x.1.1 x.1.2 x.2

def triangle (H : NetworkValue) (s : ℝ) : Evaluation :=
  fun T => H.val (triShape s) (unpack T) ^ (2/3:ℝ)

theorem local_triangle (H : NetworkValue) (s : ℝ) : MonotoneLocal (triangle H s) := by
  intro I J K L M N _ _ _ _ _ _ A B C T
  have hk : Local (triShape s) (triShape s)
      (fun (y : (L × M) × N) (x : (I × J) × K) =>
        A y.1.1 x.1.1 * B y.1.2 x.1.2 * C y.2 x.2) := by
    refine .mul (.mul ?_ ?_) ?_
    · exact .single (top s) _ fun _ _ _ _ hy hx => by rw [hy.1.1 rfl,hx.1.1 rfl]
    · exact .single (ray s 1) _ fun _ _ _ _ hy hx => by rw [hy.1.2 rfl,hx.1.2 rfl]
    · exact .single center _ fun _ _ _ _ hy hx => by rw [hy.2 rfl,hx.2 rfl]
  exact Real.rpow_le_rpow (H.nonneg _ _) (H.mono _ _ hk (by
    intro y
    simp [unpack,localImage,Fintype.sum_prod_type,Finset.mul_sum,mul_assoc])) (by norm_num)

theorem product_triangle (H : NetworkValue) (s : ℝ) : Multiplicative (triangle H s) := by
  intro I J K L M N _ _ _ _ _ _ T U
  simp only [triangle]
  rw [← Real.mul_rpow (H.nonneg _ _) (H.nonneg _ _), ← H.product]
  congr 1
  let e : (((I × L) × (J × M)) × (K × N)) ≃ ((I × J) × K) × ((L × M) × N) :=
    ⟨fun x => (((x.1.1.1,x.1.2.1),x.2.1),((x.1.1.2,x.1.2.2),x.2.2)),
      fun y => (((y.1.1.1,y.2.1.1),(y.1.1.2,y.2.1.2)),(y.1.2,y.2.2)),
      fun _ => rfl, fun _ => rfl⟩
  refine H.relabel _ _ _ _ e ?_ (fun _ => rfl)
  intro p x y
  simp [Agree,triShape,e,Prod.ext_iff,imp_and]
  tauto

theorem wire_triangle (H : NetworkValue) (s : ℝ)
    (ha : AdditiveBlocks (triangle H s)) : WireLaw (triangle H s) := by
  intro I _ _
  cases isEmpty_or_nonempty I with
  | inr h =>
    let e := Equiv.prodPUnit (I × I)
    have he : H.val (triShape s) (unpack (wire I)) =
        H.val (leg (top s) ⊠ₛ leg (ray s 1)) (wireArray I) := by
      refine H.relabel _ _ _ _ e ?_ (fun _ => rfl)
      intro p x y
      exact ⟨fun h => h.1, fun h => ⟨h,fun _ => Subsingleton.elim _ _⟩⟩
    simp only [triangle]
    rw [he,H.wire,vertical,Real.rpow_one]
  | inl h =>
    let e : I → I ⊕ I → ℂ := fun _ _ => 0
    let d : Unit → Unit ⊕ Unit → ℂ := fun _ _ => 0
    let X := wire I
    let T := blockSum X X
    have h₁ : triangle H s X ≤ triangle H s T := by
      have hh : localImage e e d T = X := funext fun i => isEmptyElim i
      exact hh ▸ local_triangle H s e e d T
    have h₂ : triangle H s T ≤ triangle H s X := by
      have hh : localImage (0 : I ⊕ I → I → ℂ) (0 : I ⊕ I → I → ℂ)
          (0 : Unit ⊕ Unit → Unit → ℂ) X = T := funext fun i => isEmptyElim i
      exact hh ▸ local_triangle H s _ _ _ X
    have he : triangle H s T = triangle H s X + triangle H s X := ha _ _
    rw [Fintype.card_eq_zero,Nat.cast_zero,Real.zero_rpow (by norm_num)]
    change triangle H s X = 0
    linarith

theorem triangle_rules (H : NetworkValue) (s : ℝ) (ha : AdditiveBlocks (triangle H s)) :
    LocalRules (triangle H s) ∧ Multiplicative (triangle H s) :=
  ⟨⟨local_triangle H s,ha,wire_triangle H s ha⟩,product_triangle H s⟩

theorem unnormalize (H : NetworkValue) (s : ℝ) (X : Triple I J K) (hp : 0 < triangle H s X) :
    H.val (triShape s) (unpack X) = (2:ℝ) ^ bits (triangle H s X) := by
  rw [bits,mul_comm,Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hp]
  simp only [triangle]
  rw [← Real.rpow_mul (H.nonneg _ _), show (2:ℝ)/3 * (3/2) = 1 by ring,Real.rpow_one]

end ATG.A.Network
