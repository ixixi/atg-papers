module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum
public import Mathlib.LinearAlgebra.Matrix.Rank

/-! # Tensor minima and sharp recovery of principal blocks

Sample a finite complex matrix by summing powers of its optimal basis
inclusion probabilities. How much of its column matroid does this retain?
The target consists of the sizes and rank increments of the positive
principal blocks. Column names and zero columns are discarded.

Theorem 1.1 relates these sums to a minimum over tensor evaluations.
The lower bound uses only the stated evaluation rules. Attainment uses
the explicit hypotheses on Q below. The recovery statements of Theorem 1.2
concern exact power sums and require no hypothesis about Q.
-/

@[expose] public section
noncomputable section
namespace ATGReview.A
open Finset
open scoped ComplexConjugate

variable {E K : Type} [Fintype E] [DecidableEq E] [Fintype K]
    {Z : Matrix K E ℂ} {b : ℝ} {p : Finset E → ℝ}

/-- The rows of L indexed by B give a left inverse on the columns in B. -/
def Reads (Z : Matrix K E ℂ) (B : Finset E) (L : Matrix E K ℂ) : Prop :=
  ∀ i ∈ B, ∀ j ∈ B, (L * Z) i j = if i = j then 1 else 0

/-- A basis of the column span, expressed as an independent set of maximum size. -/
def Basis (Z : Matrix K E ℂ) (B : Finset E) : Prop :=
  (∃ L, Reads Z B L) ∧ ∀ D M, Reads Z D M → D.card ≤ B.card

/-- A probability distribution supported on bases. -/
def Distribution (Z : Matrix K E ℂ) (p : Finset E → ℝ) : Prop :=
  (∀ B, 0 ≤ p B) ∧ ∑ B, p B = 1 ∧ ∀ B, 0 < p B → Basis Z B

/-- Probability that a random basis contains label i. -/
def load (p : Finset E → ℝ) (i : E) : ℝ := ∑ B, if i ∈ B then p B else 0

/-- The base polytope consists of the inclusion probability vectors. -/
def polytope (Z : Matrix K E ℂ) : Set (E → ℝ) :=
  {u | ∃ p, Distribution Z p ∧ load p = u}

/-- The distribution maximizes the sum of b-th powers of the loads. -/
def Optimal (Z : Matrix K E ℂ) (b : ℝ) (p : Finset E → ℝ) : Prop :=
  Distribution Z p ∧ IsMaxOn (fun u : E → ℝ => ∑ i, u i ^ b) (polytope Z) (load p)

/-- Positive loads, each counted once. -/
def levels (p : Finset E → ℝ) : Finset ℝ := (univ.image (load p)).filter (0 < ·)

/-- The block of labels with load t. -/
def block (p : Finset E → ℝ) (t : ℝ) := univ.filter fun j => load p j = t

/-- Labels preceding the block at t, in increasing order of load. -/
def before (p : Finset E → ℝ) (t : ℝ) := univ.filter fun j => load p j < t

/-- Rank of the submatrix on columns S. -/
def rankOn (Z : Matrix K E ℂ) (S : Finset E) : ℕ :=
  (Z.submatrix id (Subtype.val : S → E)).rank

/-- Rank gained by adding the block at t to the preceding labels. -/
def increment (Z : Matrix K E ℂ) (p : Finset E → ℝ) (t : ℝ) :=
  rankOn Z (univ.filter fun j => load p j ≤ t) - rankOn Z (before p t)

/-- Equation (14). Only positive loads enter, even for exponent zero. -/
def sample (p : Finset E → ℝ) (s : ℝ) : ℝ :=
  ∑ j, if 0 < load p j then load p j ^ s else 0

/-- Section 2. An optimizer exists and every interior exponent gives the same loads. -/
theorem optimal_loads (Z : Matrix K E ℂ) (hb : 0 < b) (hb' : b < 1) :
    ∃ p, Optimal Z b p ∧ ∀ (c : ℝ) (q : Finset E → ℝ), 0 < c → c < 1 →
      Optimal Z c q → load p = load q := by
  sorry

/-- Section 2. Zero loads detect zero columns. At each positive level t,
the block has rank increment t times its size. After the preceding levels
are contracted, every remaining set has rank at least t times its size,
and every set attaining equality is contained in this block. -/
theorem principal_blocks (hp : Optimal Z b p) (hb : 0 < b) (hb' : b < 1) :
    (∀ j, load p j = 0 ↔ ∀ k, Z k j = 0) ∧
    ∀ t ∈ levels p, (increment Z p t : ℝ) = (block p t).card * t ∧
      ∀ S : Finset E, (∀ j ∈ S, t ≤ load p j) →
        let r := (rankOn Z (before p t ∪ S) : ℝ) - rankOn Z (before p t)
        (S.card : ℝ) * t ≤ r ∧ ((S.card : ℝ) * t = r → S ⊆ block p t) := by
  sorry

/-- Section 5.1. The continuous curve counts nonzero columns at zero and rank at one. -/
theorem sample_curve (hp : Optimal Z b p) (hb : 0 < b) (hb' : b < 1) :
    Continuous (sample p) ∧
    (∀ s : ℝ, sample p s = ∑ t ∈ levels p, ((block p t).card : ℝ) * t ^ s) ∧
    sample p 0 = ((univ.filter (fun j => ¬∀ k, Z k j = 0)).card : ℝ) ∧
    sample p 1 = (rankOn Z univ : ℝ) := by
  sorry

/-- Complex arrays with three factors. -/
abbrev Tensor (I J L : Type) := I → J → L → ℂ

/-- One real-valued evaluation across all finite formats. -/
abbrev Evaluation := ∀ {I J L : Type} [Fintype I] [Fintype J] [Fintype L], Tensor I J L → ℝ

/-- The tensor of Z places each column on the diagonal of the two label factors. -/
def tensor (Z : Matrix K E ℂ) : Tensor E E K := fun i j k => if i = j then Z k i else 0

/-- Direct sum with independent coordinate blocks on all three factors. -/
def direct {I J L U V W : Type} (X : Tensor I J L) (Y : Tensor U V W) :
    Tensor (I ⊕ U) (J ⊕ V) (L ⊕ W)
  | .inl i, .inl j, .inl k => X i j k
  | .inr u, .inr v, .inr w => Y u v w
  | _, _, _ => 0

/-- Separate linear maps cannot increase the evaluation. It adds on direct
sums and multiplies on tensor products grouped factor by factor. -/
def Rules (f : Evaluation) : Prop :=
  (∀ {I J L U V W : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype U] [Fintype V] [Fintype W]
    (a : U → I → ℂ) (d : V → J → ℂ) (e : W → L → ℂ) (X : Tensor I J L),
    f (fun u v w => ∑ i, a u i * ∑ j, d v j * ∑ k, e w k * X i j k) ≤ f X) ∧
  (∀ {I J L U V W : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype U] [Fintype V] [Fintype W]
    (X : Tensor I J L) (Y : Tensor U V W), f (direct X Y) = f X + f Y) ∧
  (∀ {I J L U V W : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype U] [Fintype V] [Fintype W]
    (X : Tensor I J L) (Y : Tensor U V W),
    f (fun i : I × U => fun j : J × V => fun k : L × W => X i.1 j.1 k.1 * Y i.2 j.2 k.2)
      = f X * f Y)

/-- The additional wire law fixes the value of a label shared by the first two factors. -/
def Admissible (b : ℝ) (f : Evaluation) : Prop :=
  Rules f ∧ ∀ (I : Type) [Fintype I] [DecidableEq I],
    f (fun i j : I => fun _ : Unit => if i = j then 1 else 0) = (Fintype.card I : ℝ) ^ (1-b)

/-- Theorem 1.1, lower bound for every admissible evaluation, without quantum input. -/
theorem tensor_lower (hp : Optimal Z b p) (hb : 0 < b) (hb' : b < 1)
    (f : Evaluation) (hf : Admissible b f) : sample p b ≤ f (tensor Z) := by
  sorry

/-- All three one-factor Gram matrices are positive multiples of the identity. -/
def Mixed {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
    [DecidableEq I] [DecidableEq J] [DecidableEq L] (X : Tensor I J L) : Prop :=
  ∃ a d e : ℝ, 0 < a ∧ 0 < d ∧ 0 < e ∧
    (∀ i u, (∑ j, ∑ k, X i j k * conj (X u j k)) = a * (if i = u then (1:ℂ) else 0)) ∧
    (∀ j v, (∑ i, ∑ k, X i j k * conj (X i v k)) = d * (if j = v then (1:ℂ) else 0)) ∧
    (∀ k w, (∑ i, ∑ j, X i j k * conj (X i j w)) = e * (if k = w then (1:ℂ) else 0))

/-- Shannon entropy in nats, with zero terms contributing zero. -/
def entropy {I : Type} [Fintype I] (u : I → ℝ) := -∑ i, u i * Real.log (u i)

/-- External hypotheses from Christandl, Vrana and Zuiddam for a singleton
quantum functional. The last bound uses a probability distribution on the
displayed support of a square matrix. Both label factors have its column marginal. -/
def QuantumInput (x y b : ℝ) (Q : Evaluation) : Prop :=
  Rules Q ∧
  (∀ {I J L : Type} [Fintype I] [Fintype J] [Fintype L], Q (0 : Tensor I J L) = 0) ∧
  (∀ {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
    [DecidableEq I] [DecidableEq J] [DecidableEq L] [Nonempty I] [Nonempty J] [Nonempty L]
    (X : Tensor I J L), Mixed X → Q X =
      (Fintype.card I : ℝ)^x * (Fintype.card J : ℝ)^y * (Fintype.card L : ℝ)^b) ∧
  (∀ {I : Type} [Fintype I] [DecidableEq I] (W : Matrix I I ℂ), tensor W ≠ 0 →
    ∃ P : Matrix I I ℝ, (∀ i j, 0 ≤ P i j) ∧ ∑ i, ∑ j, P i j = 1 ∧
      (∀ i j, 0 < P i j → W i j ≠ 0) ∧ Real.log (Q (tensor W)) ≤
      x * entropy (fun j => ∑ i, P i j) + y * entropy (fun j => ∑ i, P i j) +
      b * entropy (fun i => ∑ j, P i j))

/-- Theorem 1.1. For any split x + y = 1-b, a Q satisfying the corresponding
input properties attains the minimum. Its existence is external. -/
theorem tensor_minimum (Z : Matrix K E ℂ) {x y : ℝ} (hb : 0 < b) (hb' : b < 1)
    (_hx : 0 ≤ x) (_hy : 0 ≤ y) (hxy : x + y = 1-b) (Q : Evaluation) (hQ : QuantumInput x y b Q) :
    Admissible b Q ∧
    IsLeast {v | ∃ f : Evaluation, Admissible b f ∧ f (tensor Z) = v} (Q (tensor Z)) ∧
    IsGreatest ((fun u : E → ℝ => ∑ j, u j ^ b) '' polytope Z) (Q (tensor Z)) ∧
    ∀ p, Optimal Z b p → Q (tensor Z) = sample p b := by
  sorry

/-- Exact samples at B determine all positive block sizes and rank increments.
P restricts each list by its column count and its number of positive blocks.
The two lists may use different ambient spaces and optimizing exponents. -/
def Identifies (B : Finset ℝ) (P : ℕ → ℕ → Prop) : Prop :=
  ∀ {I J U V : Type} [Fintype I] [DecidableEq I] [Fintype J]
    [Fintype U] [DecidableEq U] [Fintype V] {X : Matrix J I ℂ} {Y : Matrix V U ℂ}
    {b c : ℝ} {p : Finset I → ℝ} {q : Finset U → ℝ},
    Optimal X b p → 0 < b → b < 1 → Optimal Y c q → 0 < c → c < 1 →
    P (Fintype.card I) (levels p).card → P (Fintype.card U) (levels q).card →
    (∀ s ∈ B, sample p s = sample q s) → ∀ t : ℝ, 0 < t →
      (block p t).card = (block q t).card ∧ increment X p t = increment Y q t

/-- Theorem 1.2(i). Any 2k distinct real positions suffice. -/
theorem real_positions (k : ℕ) (B : Finset ℝ) (h : 2*k ≤ B.card) :
    Identifies B (fun _ l => l ≤ k) := by
  sorry

/-- Theorem 1.2(i). For fixed nonnegative rational positions this count is sharp. -/
theorem rational_positions (k : ℕ) (B : Finset ℚ) (h : ∀ s ∈ B, 0 ≤ s) :
    Identifies (B.image (fun s : ℚ => (s : ℝ))) (fun _ l => l ≤ k) ↔ 2*k ≤ B.card := by
  sorry

/-- Disjoint union of index sets of sizes m i. -/
abbrev Labels {I : Type} (m : I → ℕ) := Σ i, Fin (m i)

/-- Lemma 5.2. Realize prescribed ratios of ranks to sizes by a rational list.
Coincident loads merge. Rank zero permits padding by zero columns. -/
theorem rational_lists {I : Type} [Fintype I] [DecidableEq I] (m r : I → ℕ) (h : ∀ i, r i ≤ m i) :
    ∃ (X : Matrix (Labels r) (Labels m) ℚ) (p : Finset (Labels m) → ℝ),
      Optimal (X.map (Rat.castHom ℂ)) (1/2) p ∧
      ∀ i (j : Fin (m i)), load p ⟨i,j⟩ = (r i : ℝ) / m i := by
  sorry

/-- Theorem 1.2(i) and Corollary 5.3. Below the threshold two rational
lists with no zero columns and k positive blocks each agree on every sample.
Only the first has load one. Including zero or one matches sizes or ranks. -/
theorem rational_collision (k : ℕ) (B : Finset ℚ) (h : ∀ s ∈ B, 0 ≤ s) (hk : B.card < 2*k) :
    ∃ (m r n u : Fin k → ℕ) (X : Matrix (Labels r) (Labels m) ℚ)
      (Y : Matrix (Labels u) (Labels n) ℚ) (p : Finset (Labels m) → ℝ) (q : Finset (Labels n) → ℝ),
      Optimal (X.map (Rat.castHom ℂ)) (1/2) p ∧ Optimal (Y.map (Rat.castHom ℂ)) (1/2) q ∧
      (∀ j, ∃ i, X i j ≠ 0) ∧ (∀ j, ∃ i, Y i j ≠ 0) ∧
      (levels p).card = k ∧ (levels q).card = k ∧ 1 ∈ levels p ∧ 1 ∉ levels q ∧
      (∀ s ∈ B, sample p (s : ℝ) = sample q (s : ℝ)) ∧
      (0 ∈ B → Fintype.card (Labels m) = Fintype.card (Labels n)) ∧
      (1 ∈ B → rankOn (X.map (Rat.castHom ℂ)) univ = rankOn (Y.map (Rat.castHom ℂ)) univ) := by
  sorry

/-- Corollary 5.3. Each known endpoint counts as one position. -/
theorem endpoints (k : ℕ) (B D : Finset ℚ) (hB : ∀ s ∈ B, s ∈ Set.Ioo (0 : ℚ) 1)
    (hD : D ⊆ {0,1}) :
    Identifies ((B ∪ D).image (fun s : ℚ => (s : ℝ))) (fun _ l => l ≤ k) ↔
      2*k ≤ B.card + D.card := by
  sorry

/-- The smaller of two possible collision sizes. The second term uses the ceiling
of the ratio 3^(q-h) / 2^h, expressed by natural division. -/
def threshold (h q : ℕ) := min (2^q) (3^h * ((3^(q-h) + 2^h - 1) / 2^h))

/-- Theorem 1.2(ii). Sharp bound on each list size for one reduced rational sample. -/
theorem sharp_size (h q M : ℕ) (hh : 0 < h) (hq : h < q) (hc : h.Coprime q) :
    Identifies {(h : ℝ) / q} (fun n _ => n ≤ M) ↔ M < threshold h q := by
  sorry

/-- At the threshold there are rational witnesses of equal size with just
one positive block each, allowing zero columns to equalize the sizes. -/
theorem first_collision (h q : ℕ) (hh : 0 < h) (hq : h < q) (_hc : h.Coprime q) :
    ∃ (r m u n : Bool → ℕ) (X : Matrix (Labels r) (Labels m) ℚ)
      (Y : Matrix (Labels u) (Labels n) ℚ) (p : Finset (Labels m) → ℝ) (v : Finset (Labels n) → ℝ),
      Optimal (X.map (Rat.castHom ℂ)) (1/2) p ∧ Optimal (Y.map (Rat.castHom ℂ)) (1/2) v ∧
      Fintype.card (Labels m) = threshold h q ∧ Fintype.card (Labels n) = threshold h q ∧
      (levels p).card = 1 ∧ (levels v).card = 1 ∧ levels p ≠ levels v ∧
      sample p ((h : ℝ) / q) = sample v ((h : ℝ) / q) := by
  sorry

/-- At one third, recovery works through seven columns and fails at eight. -/
theorem third_sample (M : ℕ) :
    threshold 1 3 = 8 ∧ (Identifies {(1 : ℝ)/3} (fun n _ => n ≤ M) ↔ M ≤ 7) := by
  sorry

/-- Theorem 1.2(iii). A single sample works for all lists outside a
countable set of positions, with no bound on list size or block count. -/
theorem generic_position :
    Set.Countable {s : ℝ | ¬ Identifies {s} (fun _ _ => True)} := by
  sorry

/-- Denominators of the explicit universal sample in Theorem 1.2(iii). -/
def denominator : ℕ → ℕ
  | 0 => 4
  | n+1 => 2 ^ (2 ^ denominator n)

/-- The reciprocal series converges to an irrational interior position
whose exact sample identifies the data for every finite complex list. -/
theorem explicit_position :
    let a := fun i => (denominator i : ℝ)⁻¹
    let s := ∑' i, a i
    Summable a ∧ s ∈ Set.Ioo (0 : ℝ) 1 ∧ (¬ ∃ x : ℚ, (x : ℝ) = s) ∧
      Identifies {s} (fun _ _ => True) := by
  sorry

end ATGReview.A
