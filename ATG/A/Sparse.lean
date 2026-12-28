module

public import ATG.A.Perturbation
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Combinatorics.Hall.Finite

/-! A rational realization on a prescribed support followed by a projection.
Each free parameter can be selected from its own prescribed infinite set. -/

@[expose] public section

noncomputable section

namespace ATG.A

open MvPolynomial

variable {r m R : ℕ}

def HallUpTo (r : ℕ) (s : Fin m → Finset (Fin R)) : Prop :=
  ∀ J : Finset (Fin m), J.card ≤ r → J.card ≤ (J.biUnion s).card

theorem matching {s : Fin m → Finset (Fin R)} (hs : HallUpTo r s)
    (e : Fin r ↪ Fin m) : ∃ f : Fin r ↪ Fin R, ∀ i, f i ∈ s (e i) := by
  have h : ∀ J : Finset (Fin r), J.card ≤ (J.biUnion (s ∘ e)).card := by
    intro J
    have hJ : (J.image e).card ≤ r := by
      rw [Finset.card_image_of_injective _ e.injective]
      simpa using J.card_le_univ
    simpa only [Finset.card_image_of_injective _ e.injective, Finset.image_biUnion,
      Function.comp_def] using hs _ hJ
  obtain ⟨f, hf, hf'⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' _).mp h
  exact ⟨⟨f, hf⟩, hf'⟩

abbrev Slot (r m R : ℕ) := (Fin r × Fin R) ⊕ (Fin R × Fin m)

def leftFactor {K : Type*} (x : Slot r m R → K) : Matrix (Fin r) (Fin R) K :=
  Matrix.of fun i j => x (.inl (i, j))

def rightFactor {K : Type*} [Zero K] (s : Fin m → Finset (Fin R))
    (x : Slot r m R → K) : Matrix (Fin R) (Fin m) K :=
  Matrix.of fun i j => if i ∈ s j then x (.inr (i, j)) else 0

def minorPoly (s : Fin m → Finset (Fin R)) (e : Fin r ↪ Fin m) :
    MvPolynomial (Slot r m R) ℚ :=
  minor (leftFactor X * rightFactor s X) e

theorem eval_minorPoly (s : Fin m → Finset (Fin R)) (e : Fin r ↪ Fin m)
    (x : Slot r m R → ℚ) :
    eval x (minorPoly s e) = minor (leftFactor x * rightFactor s x) e := by
  unfold minorPoly minor
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp [RingHom.mapMatrix_apply, Matrix.mul_apply, leftFactor, rightFactor]

/-- A witness for a single minor. Its parameters need not satisfy the final
constraints on free entries. -/
def selector (e : Fin r ↪ Fin m) (f : Fin r ↪ Fin R) : Slot r m R → ℚ
  | .inl (i, j) => if f i = j then 1 else 0
  | .inr (j, k) => if ∃ i, f i = j ∧ e i = k then 1 else 0

theorem selected_identity {s : Fin m → Finset (Fin R)} {e : Fin r ↪ Fin m}
    {f : Fin r ↪ Fin R} (hf : ∀ i, f i ∈ s (e i)) :
    (leftFactor (selector e f) * rightFactor s (selector e f)).submatrix id e = 1 := by
  ext i j
  simp only [Matrix.submatrix_apply, id_eq, Matrix.mul_apply, leftFactor, Matrix.of_apply,
    selector, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  by_cases h : i = j
  · subst j
    simp [rightFactor, hf, selector]
  · simp [rightFactor, selector, h]

theorem minorPoly_ne_zero {s : Fin m → Finset (Fin R)} (hs : HallUpTo r s)
    (e : Fin r ↪ Fin m) : minorPoly s e ≠ 0 := by
  obtain ⟨f, hf⟩ := matching hs e
  intro he
  have h := eval_minorPoly s e (selector e f)
  rw [he, map_zero, minor, selected_identity hf, Matrix.det_one] at h
  exact zero_ne_one h

theorem sparse_realization {s : Fin m → Finset (Fin R)} (hs : HallUpTo r s)
    (D : Slot r m R → Set ℚ) (hD : ∀ i, (D i).Infinite) :
    ∃ (P : Matrix (Fin r) (Fin R) ℚ) (S : Matrix (Fin R) (Fin m) ℚ),
      (∀ i j, P i j ∈ D (.inl (i, j))) ∧
      (∀ i j, i ∈ s j → S i j ∈ D (.inr (i, j))) ∧
      (∀ i j, i ∉ s j → S i j = 0) ∧ Uniform (P * S) := by
  classical
  let p := ∏ e : Fin r ↪ Fin m, minorPoly s e
  have hp : p ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun e _ => minorPoly_ne_zero hs e)
  obtain ⟨x, hx, hn⟩ : ∃ x ∈ Set.pi .univ D, eval x p ≠ 0 := by
    by_contra! h
    exact hp (MvPolynomial.funext_set D hD (fun x hx => by rw [h x hx, map_zero]))
  refine ⟨leftFactor x, rightFactor s x, fun i j => hx _ (Set.mem_univ _), ?_, ?_, ?_⟩
  · intro i j hij
    simpa [rightFactor, hij] using hx (.inr (i, j)) (Set.mem_univ _)
  · intro i j hij
    simp [rightFactor, hij]
  · intro e
    unfold p at hn
    rw [map_prod] at hn
    rw [← eval_minorPoly]
    exact Finset.prod_ne_zero_iff.mp hn e (Finset.mem_univ e)

end ATG.A
