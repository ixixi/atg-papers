module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import ATG.Graphs.Classification
public import ATG.Graphs.PathNumber
public import ATG.Graphs.Sharp
public import ATG.Graphs.Individual
public import ATG.Graphs.Near
public import ATG.Graphs.Plane.Existence

/-! # Equality and sharp information bounds for bipartite graph tensor prices

The graph has a nonempty edge set E. Injectivity of the endpoint pair
encodes simplicity. Prices and entropies are in natural units. The ordered
planar input uses the edge leg last, while the type calculations use it
in the middle. Both orientations use the same evaluation with permuted
arguments. The simultaneous laws are realized by a spectral plane.

After existence, two results compare the graph price with the maximum entropy
score. The next four concern individual laws and the optimal coefficient.
The last two concern the price loss as a graph approaches a full rectangle.
-/

@[expose] public section
noncomputable section
namespace ATGReview.Graphs

open Filter Topology Real Equiv Relation
open scoped Matrix

/-! ## Evaluations on the ordered triangle -/

/-- A three-way array over the complex numbers. -/
abbrev Triple (I J K : Type) := I → J → K → ℂ

section

variable {I J K I' J' K' : Type}

/-- Independent matrices on the three factors. The first index of each
matrix is an output coordinate. -/
def localImage [Fintype I] [Fintype J] [Fintype K]
    (a : I' → I → ℂ) (b : J' → J → ℂ) (c : K' → K → ℂ) (X : Triple I J K) :
    Triple I' J' K' :=
  fun i j k => ∑ x, a i x * ∑ y, b j y * ∑ z, c k z * X x y z

/-- Direct sum, with zero entries outside the two summands. -/
def blockSum (X : Triple I J K) (Y : Triple I' J' K') :
    Triple (I ⊕ I') (J ⊕ J') (K ⊕ K')
  | .inl i, .inl j, .inl k => X i j k
  | .inr i, .inr j, .inr k => Y i j k
  | _, _, _ => 0

/-- Kronecker delta. -/
def delta [DecidableEq I] (i x : I) : ℂ := if i = x then 1 else 0

end

/-- A real value on arrays of every finite format. -/
abbrev Evaluation := ∀ {I J K : Type} [Fintype I] [Fintype J] [Fintype K], Triple I J K → ℝ

/-- Independent linear maps cannot increase the value. -/
def MonotoneLocal (f : Evaluation) : Prop :=
  ∀ {I J K I' J' K' : Type} [Fintype I] [Fintype J] [Fintype K]
    [Fintype I'] [Fintype J'] [Fintype K']
    (a : I' → I → ℂ) (b : J' → J → ℂ) (c : K' → K → ℂ) (X : Triple I J K),
    f (localImage a b c X) ≤ f X

/-- Direct sums in all three legs add values. -/
def AdditiveBlocks (f : Evaluation) : Prop :=
  ∀ {I J K I' J' K' : Type} [Fintype I] [Fintype J] [Fintype K]
    [Fintype I'] [Fintype J'] [Fintype K'] (X : Triple I J K) (Y : Triple I' J' K'),
    f (blockSum X Y) = f X + f Y

/-- An identity matrix with one trivial leg. -/
def wire (I : Type) [DecidableEq I] : Triple I I Unit := fun i j _ => delta i j

/-- Unit-distance normalization for a shared label. -/
def WireLaw (f : Evaluation) : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I],
    f (wire I) = (Fintype.card I : ℝ) ^ (2 / 3 : ℝ)

/-- The three rules for a pair of sites at unit distance. -/
def LocalRules (f : Evaluation) : Prop := MonotoneLocal f ∧ AdditiveBlocks f ∧ WireLaw f

section

variable {I J K I' J' K' : Type}

/-- Tensor product grouped by site. -/
def grouped (X : Triple I J K) (Y : Triple I' J' K') :
    Triple (I × I') (J × J') (K × K') :=
  fun i j k => X i.1 j.1 k.1 * Y i.2 j.2 k.2

end

/-- Grouped products multiply values. -/
def Multiplicative (f : Evaluation) : Prop :=
  ∀ {A B C D E F : Type} [Fintype A] [Fintype B] [Fintype C]
      [Fintype D] [Fintype E] [Fintype F] (X : Triple A B C) (Y : Triple D E F),
      f (grouped X Y) = f X * f Y

/-- Exchange the two endpoints while retaining the edge in the middle. -/
def reverseSites (f : Evaluation) : Evaluation :=
  fun {_ _ _} [_] [_] [_] T => f (fun i j k => T k j i)

/-- Require the evaluation rules in both endpoint orders. -/
def Both (f : Evaluation) : Prop :=
  (LocalRules f ∧ Multiplicative f) ∧
  LocalRules (reverseSites f) ∧ Multiplicative (reverseSites f)

/-- Write the edge leg in the middle for the local graph arguments. -/
def middle (f : Evaluation) : Evaluation :=
  fun {_ _ _} [_] [_] [_] T => f (fun i j e => T i e j)

/-! ## A single finite Walsh test -/

/-- Binary words of length k. -/
abbrev Word (k : ℕ) := Fin k → ZMod 2

/-- Unnormalized Walsh matrix. -/
def walsh (K : Type*) [Field K] (k : ℕ) : Matrix (Word k) (Word k) K :=
  Matrix.of fun x y => if (∑ i, x i * y i) = 0 then 1 else -1

/-- List of columns from the coordinate and Walsh bases. -/
def twoBases (K : Type*) [Field K] (k : ℕ) :
    Matrix (Word k) (Word k ⊕ Word k) K := Matrix.fromCols 1 (walsh K k)

/-- Write the column label twice and put the coordinate leg last. -/
def listTensor {I L : Type} {K : Type*} [Field K] [DecidableEq I]
    (U : Matrix L I K) (x x' : I) (z : L) :=
  if x = x' then U z x else 0

/-- Rectangle width in the estimate from the two bases. -/
def width : ℝ := 1 + Real.sqrt 3

/-- Price measured in bits for the Walsh test. -/
def bits (x : ℝ) := 3 / 2 * Real.logb 2 x

/-- Relative size of the correction in the rectangle calculation. -/
def ratio (k : ℕ) : ℝ := (2 : ℝ) ^ ((k : ℝ) - 3 * k / width)

/-- Correction to the entropy bound at dimension 2^k. -/
def excess (k : ℕ) : ℝ := width - 5 / 2 + width * Real.logb 2 (1 - ratio k)

/-- The local and product laws with the edge leg last, together with
inequality (W) at k = 64. -/
def WalshRules (f : Evaluation) : Prop :=
  LocalRules f ∧ Multiplicative f ∧
    3/2 * (64:ℝ) + 1 + excess 64 ≤ bits (f (listTensor (twoBases ℂ 64)))

/-- Use one evaluation at all three orderings. The graph estimates can
then take the edge leg in the middle and either endpoint first. -/
def System (f : Evaluation) : Prop := WalshRules f ∧ Both (middle f)

/-- There is a single evaluation satisfying these laws, fixed before the
graph, sampling law and sequence of graphs are chosen. -/
theorem realization : ∃ f : Evaluation, System f :=
  ATG.Graphs.system_exists

/-! ## Graphs and entropy -/

open scoped Classical

/-- Probability laws, allowing zero masses. -/
def laws (E : Type*) [Fintype E] : Set (E → ℝ) :=
  {p | (∀ e, 0 ≤ p e) ∧ ∑ e, p e = 1}

section

variable {E I J : Type*} [Fintype E] [Fintype I] [Fintype J]

/-- Shannon entropy with natural logarithms. -/
def entropy (p : E → ℝ) : ℝ := ∑ e, negMulLog (p e)

/-- Pushforward mass at i. -/
def marginal (f : E → I) (p : E → ℝ) (i : I) : ℝ :=
  ∑ e, if f e = i then p e else 0

/-- Half the sum of edge entropy and the two endpoint entropies. -/
def score (l : E → I) (r : E → J) (p : E → ℝ) : ℝ :=
  (entropy p + entropy (marginal l p) + entropy (marginal r p)) / 2

end

section

variable {E D I J : Type}

/-- Record both endpoints. -/
def pair (x : D → I) (y : D → J) : D → I × J := fun d => (x d,y d)

/-- Incidence array with the edge label in the middle. -/
def edges (l : E → I) (r : E → J) : Triple I E J :=
  fun i e j => if i = l e ∧ j = r e then 1 else 0

/-- Adjacency on edges by a common endpoint. -/
def touch (x : E → I) (y : E → J) (e d : E) : Prop := x e = x d ∨ y e = y d

/-- Components with at least one edge. -/
abbrev Component (x : E → I) (y : E → J) := Quotient (EqvGen.setoid (touch x y))

/-- Component of an edge. -/
def component (x : E → I) (y : E → J) (e : E) : Component x y :=
  Quotient.mk (EqvGen.setoid (touch x y)) e

/-- Every component with an edge contains all its endpoint pairs. -/
def Bicliques (x : E → I) (y : E → J) : Prop :=
  ∀ a b, component x y a = component x y b → ∃ e, x e = x a ∧ y e = y b

/-- Three edges z, a, b of a rectangle whose opposite corner is absent. -/
def Path (x : E → I) (y : E → J) (z a b : E) : Prop :=
  y a = y z ∧ x b = x z ∧ ∀ e, x e = x a → y e ≠ y b

variable [Fintype D] [Fintype I] [Fintype J]

/-- Graph price in natural units. -/
def fee (f : Evaluation) (l : D → I) (r : D → J) : ℝ :=
  (3/2:ℝ) * log (f (edges l r))

/-- Multiplicity of i in x. -/
def tally (x : D → I) (i : I) : ℕ := Fintype.card {d // x d = i}

variable [Fintype E]

/-- Larger of two endpoint degrees on one side of the path. -/
def pathDegree (x : E → I) (z a : E) : ℝ := max (tally x (x z):ℝ) (tally x (x a):ℝ)

end

section

variable {f : Evaluation}

variable {E I J : Type} [Fintype E] [Fintype I] [Fintype J] [Nonempty E] {p : E → ℝ}
  {x : E → I} {y : E → J} {z a b : E}

/-- Choose a maximizing law independently of the planar evaluation.
Failure of completeness gives a uniform positive gap for this graph. -/
theorem classification (hi : Function.Injective (pair x y)) :
    ∃ p ∈ laws E, IsMaxOn (score x y) (laws E) p ∧
      (∀ f : Evaluation, System f →
        score x y p ≤ fee (middle f) x y ∧
        (fee (middle f) x y = score x y p ↔ Bicliques x y)) ∧
      (¬ Bicliques x y → ∃ ε : ℝ, 0 < ε ∧ ∀ f : Evaluation, System f →
        ∀ q ∈ laws E, score x y q + ε < fee (middle f) x y) :=
  ATG.Graphs.graph_classification hi

/-- An induced path gives both degree-sensitive and size-only lower bounds. -/
theorem path_gap (hf : System f) (hp : p ∈ laws E) (hi : Function.Injective (pair x y))
    (h : Path x y z a b) (hm : IsMaxOn (score x y) (laws E) p) :
    1/(12500*Fintype.card E * (pathDegree x z a * pathDegree y z b)^((2:ℝ)/3)) <
      fee (middle f) x y - score x y p ∧
    1/(12500*(Fintype.card E:ℝ)^((7:ℝ)/3)) <
      fee (middle f) x y - score x y p :=
  ATG.Graphs.graph_number hf hp hi h hm

end

/-! ## Type prices and information -/

section

variable {D I J : Type} [Fintype D] [DecidableEq D] [Fintype I] [Fintype J]

/-- Permute the positions of a word. -/
def permWord (x : D → I) (g : Perm D) : D → I := x ∘ g.symm

/-- Price of the graph formed by simultaneously permuting two words. -/
def classFee (f : Evaluation) (x : D → I) (y : D → J) : ℝ :=
  fee f (permWord x) (permWord y)

/-- Repeat the sample n times. -/
def copies (x : D → I) (n : ℕ) : Fin n × D → I := x ∘ Prod.snd

/-- Price on permuted copies of the sample. -/
def batch (f : Evaluation) (x : D → I) (y : D → J) (n : ℕ) : ℝ :=
  classFee f (copies x n) (copies y n)

/-- Supremum of the per-letter prices for positive repetition counts. -/
def empiricalFee (f : Evaluation) (x : D → I) (y : D → J) : ℝ :=
  -sInf ((fun n : ℕ => -batch f x y n / n) '' Set.Ici 1) / (Fintype.card D : ℝ)

end

/-- Approximate mass w by a positive count on scale n. -/
def samples (n : ℕ) (w : ℝ) : ℕ := ⌊(n:ℝ) * w⌋₊ + 1

section

variable {E : Type}

/-- One index per occurrence in the approximating sample. -/
abbrev Sample (n : ℕ) (p : E → ℝ) := Σ e, Fin (samples n (p e))

end

section

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J]

/-- Regularized price on the approximating sample. -/
def approxPrice (f : Evaluation) (l : A → I) (r : A → J) (p : A → ℝ) (n : ℕ) : ℝ :=
  empiricalFee f (l ∘ (Sigma.fst : Sample n p → A)) (r ∘ Sigma.fst)

/-- Type price obtained by taking the limit as the scale tends to infinity. -/
def typePrice (f : Evaluation) (l : A → I) (r : A → J) (p : A → ℝ) : ℝ :=
  limUnder atTop (approxPrice f l r p)

/-- Mutual information of the observed values. -/
def information (l : A → I) (r : A → J) (p : A → ℝ) : ℝ :=
  entropy (marginal l p) + entropy (marginal r p) - entropy (marginal (pair l r) p)

/-- Sum of marginal entropies minus the type price. -/
def deficit (f : Evaluation) (l : A → I) (r : A → J) (p : A → ℝ) : ℝ :=
  entropy (marginal l p) + entropy (marginal r p) - typePrice f l r p

/-- Excess of the type price over the half-sum of the three entropies. -/
def gain (f : Evaluation) (l : A → I) (r : A → J) (p : A → ℝ) : ℝ :=
  information l r p / 2 - deficit f l r p

variable {W : Type}

/-- Conditional law on a nonempty branch. -/
def branch (c : A → W) (p : A → ℝ) (w : W) (a : A) :=
  (if c a = w then p a else 0) / marginal c p w

/-- Independence of the two observations conditional on each component. -/
def ComponentProduct (x : A → I) (y : A → J) (p : A → ℝ) : Prop :=
  ∀ w : Component x y, ∀ i j, let q := branch (component x y) p w
    marginal (pair x y) q (i,j) = marginal x q i * marginal y q j

/-- Enumerate components using the quotient map on a finite set. -/
@[instance_reducible] def componentFinite (x : A → I) (y : A → J) : Fintype (Component x y) :=
  Fintype.ofSurjective (component x y) Quotient.mk_surjective

end

attribute [local instance] componentFinite

/-- Three edge masses in positions 00, 10 and 01. -/
def cell (z x y : ℝ) : Bool → Bool → ℝ
  | false, false => z
  | true, false => x
  | false, true => y
  | true, true => 0

/-- Path law with outer masses x and y. -/
def three (x y : ℝ) (a : Bool × Bool) : ℝ := cell (1-x-y) x y a.1 a.2

/-- Information of the path law. -/
def threeInfo (x y : ℝ) := information Prod.fst Prod.snd (three x y)

/-- Excess of the path law. -/
def threeGain (f : Evaluation) (x y : ℝ) := gain f Prod.fst Prod.snd (three x y)

/-- Normalize masses s, 1, t in path order. -/
def pathLaw (s t : ℝ) := three (s/(1+s+t)) (t/(1+s+t))

/-- Excess multiplied by the total unnormalized mass. -/
def pathGain (f : Evaluation) (s t : ℝ) := (1+s+t) * gain f Prod.fst Prod.snd (pathLaw s t)

/-- Homogeneous path excess divided by the two outer masses. -/
def pathRatio (f : Evaluation) (s t : ℝ) := pathGain f s t / (s*t)

/-- Range of the path ratio over positive parameters. -/
def ratios (f : Evaluation) : Set ℝ := {a | ∃ s t, 0 < s ∧ 0 < t ∧ pathRatio f s t = a}

/-- Supremum of the path ratio. -/
def alpha (f : Evaluation) := sSup (ratios f)

/-- All finite excess-to-information ratios at positive mutual information. -/
def informationRatios (f : Evaluation) : Set ℝ :=
  {v | ∃ (D L R : Type) (_ : Fintype D) (_ : Fintype L) (_ : Fintype R)
    (l : D → L) (r : D → R) (q : D → ℝ), q ∈ laws D ∧ 0 < information l r q ∧
      v = gain f l r q / information l r q}

section

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J] {p : A → ℝ}
  {x : A → I} {y : A → J} {f : Evaluation}

/-- On the positive support, the excess vanishes exactly at componentwise independence. -/
theorem law_equality (hf : System f) (hp : p ∈ laws A) (h : ∀ a, 0 < p a)
    (x : A → I) (y : A → J) :
    (gain (middle f) x y p = 0 ↔ ComponentProduct x y p) ∧
    (gain (middle f) x y p = 0 ↔ information x y p = entropy (marginal (component x y) p)) :=
  ATG.Graphs.individual_equality hf hp h x y

/-- Resolve the excess and residual information by components, then bound the former. -/
theorem residual_bound (hf : Both f) (hp : p ∈ laws A) (h : ∀ a, 0 < p a)
    (x : A → I) (y : A → J) :
    let c := component x y
    gain f x y p = ∑ w, marginal c p w * gain f x y (branch c p w) ∧
    information x y p - entropy (marginal c p) =
      ∑ w, marginal c p w * information x y (branch c p w) ∧
    gain f x y p ≤ alpha f * (information x y p - entropy (marginal c p)) :=
  ATG.Graphs.residual_bound hf hp h x y

end

/-- First endpoint of the three-edge path. -/
def leftBit (e : Fin 3) : Bool := decide (e = 1)

/-- Second endpoint of the three-edge path. -/
def rightBit (e : Fin 3) : Bool := decide (e = 2)

section

variable {f : Evaluation}

/-- No smaller coefficient works even for positive laws on this binary path. -/
theorem binary_sharp (hf : Both f) {b : ℝ}
    (hb : ∀ q ∈ laws (Fin 3), (∀ a, 0 < q a) →
       gain f leftBit rightBit q ≤ b *
        (information leftBit rightBit q - entropy (marginal (component leftBit rightBit) q))) :
    alpha f ≤ b :=
  ATG.Graphs.residual_sharp hf hb

/-- The sharp coefficient is attained as a limit on the balanced path. -/
theorem sharp (hf : System f) :
    1/4300 < alpha (middle f) ∧ alpha (middle f) ≤ 1/2 ∧
    Tendsto (fun u => threeGain (middle f) u u / threeInfo u u) (𝓝[>] 0)
      (𝓝 (alpha (middle f))) ∧
    IsLUB (informationRatios (middle f)) (alpha (middle f)) :=
  ⟨ATG.Graphs.alpha_number hf, (ATG.Graphs.alpha_bounds hf.2).2,
   ATG.Graphs.balanced_sharp hf.2, ATG.Graphs.sharp_constant hf.2⟩

end

/-! ## Missing pairs -/

/-- First-order loss coefficient. Its strict positivity is open. -/
def coefficient (f : Evaluation) := 1/2 - alpha f

/-- Uniform probability on a nonempty finite set. -/
def flat (E : Type) [Fintype E] : E → ℝ := fun _ => (Fintype.card E : ℝ)⁻¹

/-- Fraction of missing pairs. -/
def holes (E I J : Type) [Fintype E] [Fintype I] [Fintype J] :=
  1 - (Fintype.card E:ℝ) / (Fintype.card I * (Fintype.card J:ℝ))

section

variable {E I J : Type} [Fintype E] [Fintype I] [Fintype J]

/-- Missing fraction in a row, or in a column after exchanging the two sides. -/
def rowMiss (J : Type) [Fintype J] (x : E → I) (i : I) :=
  1 - (tally x i:ℝ) / Fintype.card J

/-- Mean squared missing fraction on one side. -/
def meanSquare (J : Type) [Fintype J] (x : E → I) :=
  ∑ i, flat I i * (rowMiss J x i)^2

/-- Sum of the two means divided by the fraction of missing pairs. -/
def scatter (x : E → I) (y : E → J) :=
  (meanSquare J x + meanSquare I y) / holes E I J

/-- Logarithm of the grid size minus the graph price. -/
def loss (f : Evaluation) (x : E → I) (y : E → J) :=
  log (Fintype.card I * (Fintype.card J:ℝ)) - fee f x y

end

section

variable {f : Evaluation} {E I J : ℕ → Type}
  [∀ k, Fintype (E k)] [∀ k, Fintype (I k)] [∀ k, Fintype (J k)]
  [∀ k, Nonempty (E k)] [∀ k, Nonempty (I k)] [∀ k, Nonempty (J k)]
  {x : ∀ k, E k → I k} {y : ∀ k, E k → J k}

/-- No restriction on aspect ratios. -/
theorem first_order (hf : Both f)
    (hi : ∀ k, Function.Injective (pair (x k) (y k))) (h : ∀ k, 0 < holes (E k) (I k) (J k))
    (hs : Tendsto (fun k => scatter (x k) (y k)) atTop (𝓝 0)) :
    Tendsto (fun k => loss f (x k) (y k) / holes (E k) (I k) (J k)) atTop
      (𝓝 (coefficient f)) :=
  ATG.Graphs.first_order hf hi h hs

/-- The converse assumes vanishing missing fractions and a positive coefficient. -/
theorem first_order_iff (hf : Both f) (hc : 0 < coefficient f)
    (hi : ∀ k, Function.Injective (pair (x k) (y k))) (h : ∀ k, 0 < holes (E k) (I k) (J k))
    (hr : Tendsto (fun k => holes (E k) (I k) (J k)) atTop (𝓝 0)) :
    Tendsto (fun k => loss f (x k) (y k) / holes (E k) (I k) (J k)) atTop
      (𝓝 (coefficient f)) ↔ Tendsto (fun k => scatter (x k) (y k)) atTop (𝓝 0) :=
  ATG.Graphs.first_order_iff hf hc hi h hr

end

end ATGReview.Graphs
