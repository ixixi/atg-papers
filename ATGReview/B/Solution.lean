module

public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Choose.Central

import ATG.B.Dimension
import ATG.B.Shift

/-! # Induced paths and cycles, and the second term in edge clique covers

Theorems 1.1 and 1.2 of the preprint. In the Boolean lattice join two sets
when one contains the other and their sizes differ by one. We count vertices
on the lower level. Thus a path through n lower sets has 2n − 1 vertices
and a cycle through n lower sets has 2n. The incidence equivalences below
exclude all chords. Indices on a cycle are taken modulo n.

The disjointness formulation and the two limits answer questions in
Section 6 of Bo Ning's arXiv:2608.11132v1. The comparison concerns the
combinatorial results, leaving the probability questions in the paper
outside its scope. -/

@[expose] public section
noncomputable section
namespace ATGReview.B
open Finset Filter
open scoped Topology

/-- A path on levels k and k + 1 of the subsets of d points.
Each upper set is the union of the two lower sets adjacent to it. -/
def LevelPath (n d k : ℕ) : Prop :=
  ∃ (S : Fin n → Finset (Fin d)) (T : Fin (n-1) → Finset (Fin d)),
    Function.Injective S ∧ Function.Injective T ∧
    (∀ i, #(S i) = k) ∧ (∀ j, #(T j) = k+1) ∧
    (∀ i j, S i ⊆ T j ↔ i.val = j.val ∨ i.val = j.val+1) ∧
    (∀ j, ∀ i h : Fin n, i.val = j.val → h.val = j.val+1 → T j = S i ∪ S h)

/-- A cycle on the same two levels. For n ≥ 3 its upper sets are distinct
since their pairs of lower neighbours are distinct. -/
def LevelCycle (n d k : ℕ) [NeZero n] : Prop :=
  ∃ S : Fin n → Finset (Fin d), Function.Injective S ∧
    (∀ i, #(S i) = k) ∧ (∀ i, #(S i ∪ S (i+1)) = k+1) ∧
    ∀ i j, S i ⊆ S j ∪ S (j+1) ↔ i = j ∨ i = j+1

/-- Theorem 1.1. Away from the extreme levels, a path visits a positive
fraction of the level. Every cycle count from three up to that same fraction
occurs. The fraction and threshold depend only on the density margin δ. -/
theorem dense (δ : ℝ) (hδ : 0 < δ) (hhalf : δ < 1/2) :
    ∃ c : ℝ, 0 < c ∧ ∃ D : ℕ, ∀ d k : ℕ, D ≤ d → δ*d ≤ k → (k:ℝ) ≤ (1-δ)*d →
      (∃ n : ℕ, c * d.choose k ≤ n ∧ LevelPath n d k) ∧
      ∀ (n : ℕ) [NeZero n], 3 ≤ n → (n:ℝ) ≤ c * d.choose k → LevelCycle n d k := by
  obtain ⟨a, ha, D, paths⟩ := ATG.B.Dense.dense_paths δ hδ hhalf
  obtain ⟨b, hb, E, cycles⟩ := ATG.B.Dense.layers δ hδ hhalf
  refine ⟨min a b, lt_min ha hb, max D E, ?_⟩
  intro d k hd lo hi
  obtain ⟨n, hn, path⟩ := paths d k ((le_max_left D E).trans hd) lo hi
  refine ⟨⟨n, le_trans (mul_le_mul_of_nonneg_right (min_le_left a b)
    (Nat.cast_nonneg _)) hn, path⟩, ?_⟩
  intro m hm h3 hu
  apply ATG.B.Dense.adjacent h3
  exact cycles d k ((le_max_right D E).trans hd) lo hi m h3
    (hu.trans (mul_le_mul_of_nonneg_right (min_le_right a b) (Nat.cast_nonneg _)))

/-- An induced path alternating between s-sets and (s − 1)-sets of 2s points,
with disjointness as adjacency across the two sides. Both ends are s-sets.
There are n vertices on that side. -/
def DisjointPath (s n : ℕ) : Prop :=
  ∃ (S : Fin n → Finset (Fin (2*s))) (T : Fin (n-1) → Finset (Fin (2*s))),
    Function.Injective S ∧ Function.Injective T ∧
    (∀ i, #(S i) = s) ∧ (∀ j, #(T j) = s-1) ∧
    ∀ i j, Disjoint (S i) (T j) ↔ i.val = j.val ∨ i.val = j.val+1

/-- Theorem 1.2. With the indicated constant shift, a disjointness path
has exactly twice the central binomial coefficient plus one s-sets.
The adjacent levels support every indicated cycle count as well. -/
theorem shift (k c : ℕ) (h : 127 ≤ c ∨ (500 ≤ k ∧ 120 ≤ c)) :
    DisjointPath (k+c) (2 * Nat.centralBinom k + 1) ∧
    ∀ (n : ℕ) [NeZero n], 3 ≤ n → n ≤ 2 * Nat.centralBinom k + 1 →
      LevelCycle n (2*(k+c)) (k+c) := by
  have designs (n : ℕ) [NeZero n] (hn : 3 ≤ n) (hu : n ≤ 2 * Nat.centralBinom k + 1) :
      ATG.B.Crown.Design n (2*(k+c)) (k+c) (2*(k+c)-(k+c)-1) := by
    rcases h with hc | ⟨hk, hc⟩
    · exact ATG.B.Dense.Central.numeric_cycles k hc hn hu
    · exact ATG.B.Dense.Central.eventual_cycles hk hc hn hu
  refine ⟨?_, fun n _ hn hu => ATG.B.Dense.adjacent hn (designs n hn hu)⟩
  have hn : 3 ≤ 2 * Nat.centralBinom k + 1 := by
    have := Nat.centralBinom_pos k
    omega
  have : NeZero (2 * Nat.centralBinom k + 1) := ⟨by omega⟩
  exact ATG.B.Dense.long_path (ATG.B.Dense.cut_cycle hn (designs _ hn le_rfl))

/-- Theorem 1.2. The maximum number of s-sets on a disjointness path is
of the order of the central binomial coefficient. The lower bound is given
by an actual path and the upper bound holds for every path. -/
theorem disjoint_bounds :
    ∃ c : ℝ, 0 < c ∧ ∃ D : ℕ, ∀ s : ℕ, D ≤ s →
      (∃ n : ℕ, c * Nat.centralBinom s ≤ n ∧ DisjointPath s n) ∧
      ∀ n : ℕ, DisjointPath s n → n ≤ Nat.centralBinom s := by
  obtain ⟨c, hc, D, paths⟩ := ATG.B.Dense.dense_paths (1/4) (by norm_num) (by norm_num)
  refine ⟨c, hc, D, ?_⟩
  intro s hs
  obtain ⟨n, hn, path⟩ := paths (2*s) s (by omega) (by push_cast; linarith)
    (by push_cast; linarith)
  exact ⟨⟨n, hn, ATG.B.Dense.long_path path⟩, fun _ hp => ATG.B.Dense.long_le hp⟩

/-- Adjacency in the original graph on 0 through N − 1. Closing the path
adds the edge between the two endpoints. We test only distinct vertices. -/
def Near (closed : Bool) (N i j : ℕ) : Prop :=
  i+1 = j ∨ j+1 = i ∨ closed = true ∧ ((i = 0 ∧ j+1 = N) ∨ (j = 0 ∧ i+1 = N))

/-- A family of t cliques covering the edges of the complement. A pair of
distinct vertices is in a common clique exactly when it is a complementary edge. -/
def Cover (closed : Bool) (N t : ℕ) : Prop :=
  ∃ K : Fin t → Finset (Fin N), ∀ i j, i ≠ j →
    ((∃ a, i ∈ K a ∧ j ∈ K a) ↔ ¬ Near closed N i j)

/-- The least number of cliques in such a cover. -/
def cc (closed : Bool) (N : ℕ) : ℕ := sInf {t | Cover closed N t}

/-- The real logarithm to base two. Only large positive arguments matter here. -/
def lg (x : ℝ) : ℝ := Real.log x / Real.log 2

private theorem cc_eq (closed : Bool) (N : ℕ) :
    cc closed N = ATG.B.Covers.cc closed N := by
  change sInf {t | ATG.B.Covers.Cliques closed N t} =
    sInf {t | ATG.B.Covers.Cover closed N t}
  exact congrArg sInf (Set.ext fun _ => ATG.B.Covers.transpose.symm)

/-- Theorem 1.2. For the complement of the path (false) or cycle (true),
the minimum is attained and the two-term estimate has bounded error. -/
theorem clique_counts (closed : Bool) :
    (∀ N : ℕ, 3 ≤ N → IsLeast {t | Cover closed N t} (cc closed N)) ∧
    ∃ C : ℝ, ∀ᶠ N in atTop, |(cc closed N:ℝ) - (lg N + lg (lg N)/2)| ≤ C := by
  constructor
  · intro N hN
    obtain ⟨_, S, T, inc⟩ := (ATG.B.Chain.least_dimension hN).1
    obtain ⟨_, _, h⟩ := ATG.B.Covers.upper hN inc closed
    rw [cc_eq]
    exact ATG.B.Covers.least h
  · simp only [cc_eq]
    exact ATG.B.Chain.clique_counts closed

/-- Theorem 1.2. The normalized correction converges to one half for each
of the two graph families. -/
theorem coefficient (closed : Bool) :
    Tendsto (fun N : ℕ => ((cc closed N:ℝ) - lg N) / lg (lg N)) atTop (𝓝 (1/2)) := by
  simp only [cc_eq]
  exact ATG.B.Covers.coefficient closed

end ATGReview.B
