module

public import ATG.A.Cuts
public import ATG.A.Comparison

/-! The Gaussian formula is applied to the code itself. We recompute the relevant
cut ranks in these coordinates so no flattening invariance is needed. -/

@[expose] public section
noncomputable section
namespace ATG.A
open Matrix

def isolate {I : Type} (X : Four I) : Bool → Bool → Matrix I (I × I × I) ℂ
  | false, false => Matrix.of fun a p => X a p.1 p.2.1 p.2.2
  | false, true  => Matrix.of fun b p => X p.1 b p.2.1 p.2.2
  | true, false  => Matrix.of fun c p => X p.1 p.2.1 c p.2.2
  | true, true   => Matrix.of fun d p => X p.1 p.2.1 p.2.2 d

def sides {I : Type} (X : Four I) : Matrix (I × I) (I × I) ℂ :=
  Matrix.of fun p q => X p.1 p.2 q.1 q.2

def levels {I : Type} (X : Four I) : Matrix (I × I) (I × I) ℂ :=
  Matrix.of fun p q => X p.1 q.1 p.2 q.2

open scoped Classical in
def indicator4 {I : Type} [AddCommGroup I] (C : AddSubgroup (I × I × I × I)) : Four I :=
  fun a b c d => if (a,b,c,d) ∈ C then 1 else 0

def codeArray (k : ℕ) : Four (Word k) := indicator4 (binaryCode k)

theorem code_entry {k : ℕ} (a b c d : Word k) :
    codeArray k a b c d = if a = b ∧ a + c = d then 1 else 0 := by
  simp [codeArray, indicator4, binaryCode_mem]

theorem isolate_code_rank (k : ℕ) (p q : Bool) :
    (isolate (codeArray k) p q).rank = 2 ^ k := by
  apply le_antisymm
  · exact (rank_le_card_height _).trans_eq (card_word k)
  let col : Bool → Bool → Word k → Word k × Word k × Word k
    | false, _, x => (x,0,x)
    | true, _, x => (0,0,x)
  have h := rank_submatrix_le (isolate (codeArray k) p q) id (col p q)
  have he : (isolate (codeArray k) p q).submatrix id (col p q) = 1 := by
    ext x y
    cases p <;> cases q <;>
      simp [isolate, col, code_entry, Matrix.one_apply, eq_comm]
  rwa [he, Matrix.rank_one, card_word] at h

theorem sides_code_rank (k : ℕ) : (sides (codeArray k)).rank = 2 ^ k := by
  apply le_antisymm
  · let A : Matrix (Word k × Word k) (Word k) ℂ :=
      Matrix.of fun p i => if p.1 = i then 1 else 0
    let B : Matrix (Word k) (Word k × Word k) ℂ :=
      Matrix.of fun i q => if i + q.1 = q.2 then 1 else 0
    let A' : Matrix (Word k × Word k) (Word k) ℂ :=
      Matrix.of fun p i => if p.1 = p.2 then A p i else 0
    have he : sides (codeArray k) = A' * B := by
      ext p q
      by_cases hp : p.1 = p.2
      · simp only [sides, Matrix.of_apply, code_entry, Matrix.mul_apply, A', A, hp,
          ite_true, true_and, ite_mul, zero_mul, one_mul, Fintype.sum_ite_eq]
        rfl
      · simp [sides, code_entry, hp, Matrix.mul_apply, A']
    rw [he]
    exact (rank_mul_le_right _ _).trans (B.rank_le_card_height.trans_eq (card_word k))
  · have h := rank_submatrix_le (sides (codeArray k)) (fun x => (x,x)) (fun y => (0,y))
    have he : (sides (codeArray k)).submatrix (fun x => (x,x)) (fun y => (0,y)) = 1 := by
      ext x y
      simp [sides, code_entry, Matrix.one_apply]
    rwa [he, Matrix.rank_one, card_word] at h

theorem levels_code_rank (k : ℕ) : (levels (codeArray k)).rank = (2 ^ k) ^ 2 := by
  have hcard : Fintype.card (Word k × Word k) = (2 ^ k) ^ 2 := by
    rw [Fintype.card_prod, card_word, sq]
  apply le_antisymm ((rank_le_card_height _).trans_eq hcard)
  let col := fun q : Word k × Word k => (q.1, q.1 + q.2)
  have h := rank_submatrix_le (levels (codeArray k)) id col
  have he : (levels (codeArray k)).submatrix id col = 1 := by
    ext ⟨x,y⟩ ⟨z,w⟩
    by_cases hx : x = z <;> simp [col, levels, code_entry, Matrix.one_apply, hx]
  rwa [he, Matrix.rank_one, hcard] at h

def sideOf (t x : ℝ) := decide (t < x)

/-- The four projections of the vertices, in order lower left, upper left,
lower right, upper right, have equal diagonal sums. -/
def linePattern (a b c d : Bool) : Prop :=
  ∃ x y z w t : ℝ, x + w = y + z ∧
    sideOf t x = a ∧ sideOf t y = b ∧ sideOf t z = c ∧ sideOf t w = d

theorem no_diagonal {a b : Bool} (hne : a ≠ b) : ¬ linePattern a b b a := by
  rintro ⟨x,y,z,w,t,hs,hx,hy,hz,hw⟩
  cases a <;> cases b <;> simp [sideOf] at hne hx hy hz hw <;> linarith

def wireCut (a b : Bool) : ℝ := if a = b then 0 else 1

/-- Ranks at all half-space cuts. The diagonal split, impossible for such
a cut, is left unspecified by giving it the dummy value 1. -/
def lineRank {I : Type} [Fintype I] (X : Four I) (a b c d : Bool) : ℕ :=
  if a = b then
    if c = d then (if a = c then 1 else (sides X).rank)
    else (isolate X true (decide (a = c))).rank
  else if c = d then (isolate X false (decide (a = c))).rank
  else if a = c then (levels X).rank else 1

/-- The two sides and the two diagonals suffice on all realizable cuts. -/
theorem line_cost (k : ℕ) (a b c d : Bool) (h : linePattern a b c d) :
    Real.logb 2 (lineRank (codeArray k) a b c d) =
      (k : ℝ) / 2 * (wireCut a b + wireCut c d + wireCut a d + wireCut b c) := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    try exact False.elim (no_diagonal (by decide) h)
  all_goals
    simp [lineRank, wireCut, isolate_code_rank, sides_code_rank, levels_code_rank,
      Real.logb_pow]
  all_goals ring

end ATG.A
