module

public import ATG.A.CVZ.States
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

/-! The weighted QR step. Padding permits arbitrary rectangular restrictions, even
when the columns are dependent. -/

@[expose] public section
noncomputable section
namespace ATG.A.CVZ
open Finset InnerProductSpace
open scoped Classical ComplexConjugate InnerProductSpace

variable {I A B : Type} [Fintype I] [Fintype A] [Fintype B]

def extend (p : I → ℝ) : I ⊕ A → ℝ
  | .inl i => p i
  | .inr _ => 0

theorem Prob.extend {p : I → ℝ} (h : Prob p) : Prob (CVZ.extend (A := A) p) := by
  refine ⟨?_, ?_⟩
  · rintro (i|a)
    · exact h.pos i
    exact le_rfl
  simp [CVZ.extend, Fintype.sum_sum_type, h.total]

def Isometric (U : B → A → ℂ) : Prop :=
  ∀ i j, (∑ b, U b i * conj (U b j)) = if i = j then 1 else 0

def weights (U : B → A → ℂ) (i : B) (j : A) := Complex.normSq (U i j)

omit [Fintype A] [Fintype B] in
theorem weights_nonneg (U : B → A → ℂ) (i : B) (j : A) : 0 ≤ weights U i j :=
  Complex.normSq_nonneg _

omit [Fintype A] in
theorem weights_total {U : B → A → ℂ} (h : Isometric U) (i : A) : ∑ b, weights U b i = 1 := by
  apply Complex.ofReal_injective
  simpa [weights, Complex.mul_conj] using h i i

def frame (e : OrthonormalBasis (I ⊕ A) ℂ (EuclideanSpace ℂ (I ⊕ A))) :
    I ⊕ A → A → ℂ := fun i j => conj (e i (.inr j))

theorem frame_isometric (e : OrthonormalBasis (I ⊕ A) ℂ (EuclideanSpace ℂ (I ⊕ A))) :
    Isometric (frame e) := by
  intro i j
  have h := e.sum_inner_mul_inner (EuclideanSpace.single (.inr j) 1)
    (EuclideanSpace.single (.inr i) 1)
  simpa [frame, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right,
    PiLp.single_apply, mul_comm, eq_comm] using h

theorem frame_row (e : OrthonormalBasis (I ⊕ A) ℂ (EuclideanSpace ℂ (I ⊕ A))) (i) :
    ∑ a, weights (frame e) i a ≤ 1 := by
  have hn := e.orthonormal.1 i
  have he : ∑ a : I ⊕ A, Complex.normSq (e i a) = 1 := by
    simp_rw [Complex.normSq_eq_norm_sq]
    rw [← EuclideanSpace.norm_sq_eq, hn, one_pow]
  rw [Fintype.sum_sum_type] at he
  simp only [weights,frame,Complex.normSq_conj]
  exact he ▸ le_add_of_nonneg_left (sum_nonneg fun _ _ => Complex.normSq_nonneg _)

def compose (U : B → A → ℂ) (L : A → I → ℂ) (i : B) (j : I) : ℂ :=
  ∑ k, U i k * L k j

theorem weighted_qr (p : I → ℝ) (L : A → I → ℂ) :
    ∃ U : I ⊕ A → A → ℂ, Isometric U ∧ (∀ i, ∑ a, weights U i a ≤ 1) ∧
      ∀ i j, compose U L i j ≠ 0 → p j ≤ extend p i := by
  let idx := Fintype.equivFin (I ⊕ A)
  let lift := fun i : I ⊕ A => toLex (-extend p i, idx i)
  have hi : Function.Injective lift := by
    intro i j h
    exact idx.injective (congrArg (fun z => (ofLex z).2) h)
  let : LinearOrder (I ⊕ A) := LinearOrder.lift' lift hi
  let : LocallyFiniteOrderBot (I ⊕ A) := LocallyFiniteOrderBot.ofIic' _
    (fun i => univ.filter (· ≤ i)) (by simp)
  let f : I ⊕ A → EuclideanSpace ℂ (I ⊕ A) :=
    fun j => WithLp.toLp 2 (fun i => match i,j with
      | .inr a, .inl k => L a k
      | _, _ => 0)
  have hdim : Module.finrank ℂ (EuclideanSpace ℂ (I ⊕ A)) = Fintype.card (I ⊕ A) := by simp
  let e := gramSchmidtOrthonormalBasis hdim f
  refine ⟨frame e, frame_isometric e, frame_row e, ?_⟩
  intro i j hn
  by_contra! h
  have hlt : Sum.inl j < i := Prod.Lex.left _ _ (neg_lt_neg h)
  have hz : ⟪e i, f (.inl j)⟫_ℂ = 0 :=
    gramSchmidtOrthonormalBasis_inv_triangular hdim f hlt
  apply hn
  simpa [PiLp.inner_apply, compose, frame, f, Fintype.sum_sum_type, mul_comm] using hz

end ATG.A.CVZ
