module

public import ATG.Foundations.Triple

/-! The first two factors share a label at unit distance. -/

@[expose] public section

noncomputable section

namespace ATG

def wire (I : Type) [DecidableEq I] : Triple I I Unit := fun i j _ => delta i j

def WireLaw (f : Evaluation) : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I],
    f (wire I) = (Fintype.card I : ℝ) ^ (2 / 3 : ℝ)

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] {f : Evaluation}

theorem zero_price_le (hm : MonotoneLocal f) (hw : WireLaw f) :
    f (0 : Triple I J K) ≤ 0 := by
  have h := hm (0 : I → Empty → ℂ) (0 : J → Empty → ℂ) (0 : K → Unit → ℂ) (wire Empty)
  have he : localImage (0 : I → Empty → ℂ) (0 : J → Empty → ℂ) (0 : K → Unit → ℂ)
      (wire Empty) = 0 := by
    funext i j k
    simp [localImage]
  rw [he, hw] at h
  simpa [Real.zero_rpow (by norm_num : (2 : ℝ) / 3 ≠ 0)] using h

theorem one_le_price (hm : MonotoneLocal f) (hw : WireLaw f)
    {X : Triple I J K} (hx : X ≠ 0) : 1 ≤ f X := by
  classical
  obtain ⟨i, j, k, h⟩ : ∃ i j k, X i j k ≠ 0 := by
    by_contra! h'
    exact hx (funext fun i => funext fun j => funext fun k => h' i j k)
  let a : Unit → I → ℂ := fun _ x => (X i j k)⁻¹ * delta i x
  let b : Unit → J → ℂ := fun _ => delta j
  let c : Unit → K → ℂ := fun _ => delta k
  have he : localImage a b c X = wire Unit := by
    funext u v w
    simp [localImage, a, b, c, wire, delta, ite_mul, mul_ite, h]
  have h' := hm a b c X
  rw [he, hw] at h'
  simpa using h'

theorem price_sum_le {L : Type} (hm : MonotoneLocal f) (ha : AdditiveBlocks f)
    (hw : WireLaw f) (X : L → Triple I J K) (s : Finset L) :
    f (∑ l ∈ s, X l) ≤ ∑ l ∈ s, f (X l) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero_price_le (I := I) (J := J) (K := K) hm hw)
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (ordinary_add_le hm ha _ _).trans (add_le_add_right ih _)

end ATG
