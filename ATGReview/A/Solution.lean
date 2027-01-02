module

public import ATG.A.SharpRecovery
public import ATG.A.CVZ.Existence
public import ATG.A.Planar.Existence

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum
public import Mathlib.LinearAlgebra.Matrix.Rank

/-! # Tensor minima, sharp recovery of principal blocks and planar price gaps

Sample a finite complex matrix by summing powers of its optimal basis
inclusion probabilities. How much of its column matroid does this retain?
The target consists of the sizes and rank increments of the positive
principal blocks. Column names and zero columns are discarded.

Theorem 1.1 relates these sums to a minimum over tensor evaluations.
The singleton quantum functional attains the minimum at every split of
the label weight. Theorem 1.2 concerns recovery from exact power sums.
Theorem 1.3 compares this local problem with prices on the entire plane.
One rational pencil works for every pair of systems and ordered triangles.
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

/-- Section 5.1. Only positive loads enter, even for exponent zero. -/
def sample (p : Finset E → ℝ) (s : ℝ) : ℝ :=
  ∑ j, if 0 < load p j then load p j ^ s else 0

/-- Section 2. An optimizer exists and every interior exponent gives the same loads. -/
theorem optimal_loads (Z : Matrix K E ℂ) (hb : 0 < b) (hb' : b < 1) :
    ∃ p, Optimal Z b p ∧ ∀ (c : ℝ) (q : Finset E → ℝ), 0 < c → c < 1 →
      Optimal Z c q → load p = load q := by
  obtain ⟨p,hp⟩ := ATG.A.optimal_exists Z hb
  exact ⟨p,hp,fun _ _ hc hc' hq => ATG.A.optimal_load hp hb hb' hq hc hc'⟩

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
  have h : ATG.A.OptimalMix Z b p := hp
  exact ⟨ATG.A.zero_load h hb hb', fun t _ =>
    ⟨(ATG.A.level_size h hb hb' t).1, ATG.A.density_step h hb hb' t⟩⟩

/-- Section 5.1. The continuous curve counts nonzero columns at zero and rank at one. -/
theorem sample_curve (hp : Optimal Z b p) (hb : 0 < b) (hb' : b < 1) :
    Continuous (sample p) ∧
    (∀ s : ℝ, sample p s = ∑ t ∈ levels p, ((block p t).card : ℝ) * t ^ s) ∧
    sample p 0 = ((univ.filter (fun j => ¬∀ k, Z k j = 0)).card : ℝ) ∧
    sample p 1 = (rankOn Z univ : ℝ) := by
  have h : ATG.A.OptimalMix Z b p := hp
  exact ⟨ATG.A.probe_continuous p, fun s => ATG.A.probe_sum (p := p) s
    (Subset.refl _) (fun _ ht => (mem_filter.mp ht).2),
    ATG.A.probe_zero h hb hb', ATG.A.probe_one h hb hb'⟩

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
  have h : ATG.A.OptimalMix Z b p := hp
  have hw : ATG.A.Weighted b f := ⟨hf.1.1,hf.1.2.1,hf.1.2.2,hf.2⟩
  have he : sample p b = ATG.A.objective b (ATG.A.loadAt p) :=
    (ATG.A.probe_sum (p := p) b (Subset.refl _) (fun _ ht => (mem_filter.mp ht).2)).trans
      (ATG.A.level_expansion h hb (Subset.refl _)).symm
  exact he.trans_le (ATG.A.weighted_lower hb hb' hw h)

/-- All three one-factor Gram matrices are positive multiples of the identity. -/
def Mixed {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
    [DecidableEq I] [DecidableEq J] [DecidableEq L] (X : Tensor I J L) : Prop :=
  ∃ a d e : ℝ, 0 < a ∧ 0 < d ∧ 0 < e ∧
    (∀ i u, (∑ j, ∑ k, X i j k * conj (X u j k)) = a * (if i = u then (1:ℂ) else 0)) ∧
    (∀ j v, (∑ i, ∑ k, X i j k * conj (X i v k)) = d * (if j = v then (1:ℂ) else 0)) ∧
    (∀ k w, (∑ i, ∑ j, X i j k * conj (X i j w)) = e * (if k = w then (1:ℂ) else 0))

/-- Shannon entropy in nats, with zero terms contributing zero. -/
def entropy {I : Type} [Fintype I] (u : I → ℝ) := -∑ i, u i * Real.log (u i)

/-- The diagonal entries of a normalized one-factor Gram matrix. -/
def Spectrum {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
    (T : Tensor I J L) (w : I → ℝ) : Prop := by
  classical
  exact (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
    ∀ i u, (∑ j, ∑ k, T i j k * conj (T u j k)) = if i = u then (w i : ℂ) else 0

/-- The singleton quantum functional of Christandl, Vrana and Zuiddam.
Take the supremum of exponentiated weighted entropies over local linear
images in marginal eigenbases. Include zero to cover the zero tensor. -/
def quantum (x y b : ℝ) : Evaluation :=
  fun {I J L} [_] [_] [_] X => sSup {v : ℝ | v = 0 ∨
    ∃ (A B C : Type) (_ : Fintype A) (_ : Fintype B) (_ : Fintype C)
      (T : Tensor A B C) (p : A → ℝ) (q : B → ℝ) (r : C → ℝ),
      (∃ (a : A → I → ℂ) (d : B → J → ℂ) (e : C → L → ℂ),
        (fun u v w => ∑ i, a u i * ∑ j, d v j * ∑ k, e w k * X i j k) = T) ∧
      Spectrum T p ∧ Spectrum (fun j k i => T i j k) q ∧ Spectrum (fun k i j => T i j k) r ∧
      v = Real.exp (x * entropy p + y * entropy q + b * entropy r)}

/-- The laws used in the two bounds. The final inequality uses a probability
distribution supported on the nonzero entries of a square matrix. -/
def SingletonLaws (x y b : ℝ) (Q : Evaluation) : Prop :=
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

private theorem quantum_eq (x y b : ℝ) : @quantum x y b = @ATG.A.CVZ.quantum x y b := by
  funext I J L i j l X
  apply congrArg sSup
  ext v
  constructor
  · rintro (h|⟨A,B,C,a,d,e,T,p,q,r,hT,⟨p₁,p₂,p₃⟩,⟨q₁,q₂,q₃⟩,⟨r₁,r₂,r₃⟩,hv⟩)
    · exact Or.inl h
    exact Or.inr ⟨A,B,C,a,d,e,T,p,q,r,hT,⟨⟨p₁,p₂⟩,⟨q₁,q₂⟩,⟨r₁,r₂⟩,p₃,q₃,r₃⟩,hv⟩
  · rintro (h|⟨A,B,C,a,d,e,T,p,q,r,hT,hs,hv⟩)
    · exact Or.inl h
    exact Or.inr ⟨A,B,C,a,d,e,T,p,q,r,hT,⟨hs.first.pos,hs.first.total,hs.rows₁⟩,
      ⟨hs.second.pos,hs.second.total,hs.rows₂⟩,⟨hs.third.pos,hs.third.total,hs.rows₃⟩,hv⟩

/-- Appendix A. The quantum functional satisfies the spectral, mixed-state
and entropy bounds, including when either label weight vanishes. -/
theorem singleton_data {x y : ℝ} (hb : 0 < b) (hb' : b < 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x + y = 1-b) :
    SingletonLaws x y b (quantum x y b) := by
  rw [quantum_eq]
  have h := ATG.A.CVZ.singleton_data hx hy hb hb' hxy
  exact ⟨⟨h.1,h.2.1,h.2.2.1⟩,h.2.2.2⟩

/-- Theorem 1.1. The same quantum functional attains the minimum on every
matrix for a given split. Its value is the maximum over the base polytope
and the sum over positive principal blocks, empty for an all-zero list. -/
theorem tensor_minimum (Z : Matrix K E ℂ) {x y : ℝ} (hb : 0 < b) (hb' : b < 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x + y = 1-b) :
    let Q : Evaluation := quantum x y b
    Admissible b Q ∧
    IsLeast {v | ∃ f : Evaluation, Admissible b f ∧ f (tensor Z) = v} (Q (tensor Z)) ∧
    IsGreatest ((fun u : E → ℝ => ∑ j, u j ^ b) '' polytope Z) (Q (tensor Z)) ∧
    ∀ p, Optimal Z b p → Q (tensor Z) = sample p b ∧
      Q (tensor Z) = ∑ t ∈ levels p, ((block p t).card : ℝ) ^ (1-b) * (increment Z p t : ℝ) ^ b := by
  rw [quantum_eq]
  have h := ATG.A.CVZ.singleton_data hx hy hb hb' hxy
  have hw := ATG.A.singleton_weighted hb' hxy h
  obtain ⟨hl,hg,hg'⟩ := ATG.A.tensor_minimum hb hb' hx hy hxy Z
  have hw' : Admissible b (ATG.A.CVZ.quantum x y b) :=
    ⟨⟨hw.1,hw.2.1,hw.2.2.1⟩,hw.2.2.2⟩
  refine ⟨hw', ⟨⟨ATG.A.CVZ.quantum x y b,hw',rfl⟩,?_⟩,hg,?_⟩
  · rintro _ ⟨f,hf,rfl⟩
    exact hl.2 ⟨f,⟨hf.1.1,hf.1.2.1,hf.1.2.2,hf.2⟩,rfl⟩
  intro p hp
  have hm : ATG.A.OptimalMix Z b p := hp
  constructor
  · have he : sample p b = ATG.A.objective b (ATG.A.loadAt p) :=
      (ATG.A.probe_sum (p := p) b (Subset.refl _) (fun _ ht => (mem_filter.mp ht).2)).trans
        (ATG.A.level_expansion hm hb (Subset.refl _)).symm
    exact (le_antisymm (ATG.A.weighted_upper hb hb' hxy h hm)
      (ATG.A.weighted_lower hb hb' hw hm)).trans he.symm
  · refine (hg' p hm).trans (Finset.sum_subset (filter_subset (0 < ·) _) ?_).symm
    intro t ht ht'
    obtain ⟨i,_,rfl⟩ := mem_image.mp ht
    have hn : 0 ≤ ATG.A.loadAt p i := by
      unfold ATG.A.loadAt
      exact sum_nonneg fun B _ => by split <;> [exact hm.1.1 B; exact le_rfl]
    have hz := le_antisymm (le_of_not_gt fun h => ht' (mem_filter.mpr ⟨ht,h⟩)) hn
    rw [(ATG.A.level_size hm hb hb' _).1, hz, mul_zero, Real.zero_rpow hb.ne', mul_zero]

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
  exact ATG.A.real_positions h

/-- Theorem 1.2(i). For fixed nonnegative rational positions this count is sharp. -/
theorem rational_positions (k : ℕ) (B : Finset ℚ) (h : ∀ s ∈ B, 0 ≤ s) :
    Identifies (B.image (fun s : ℚ => (s : ℝ))) (fun _ l => l ≤ k) ↔ 2*k ≤ B.card := by
  exact ATG.A.rational_positions k B h

/-- Disjoint union of index sets of sizes m i. -/
abbrev Labels {I : Type} (m : I → ℕ) := Σ i, Fin (m i)

/-- Lemma 5.2. Realize prescribed ratios of ranks to sizes by a rational list.
Coincident loads merge. Rank zero permits padding by zero columns. -/
theorem rational_lists {I : Type} [Fintype I] [DecidableEq I] (m r : I → ℕ) (h : ∀ i, r i ≤ m i) :
    ∃ (X : Matrix (Labels r) (Labels m) ℚ) (p : Finset (Labels m) → ℝ),
      Optimal (X.map (Rat.castHom ℂ)) (1/2) p ∧
      ∀ i (j : Fin (m i)), load p ⟨i,j⟩ = (r i : ℝ) / m i := by
  exact ATG.A.realize_blocks m r h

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
  obtain ⟨m,r,n,u,X,Y,p,q,hp,hq,hx,hy,px,py,lx,ly,he⟩ := ATG.A.rational_collision B h hk
  have hl := (ATG.A.loopless_probe hp (by norm_num) (by norm_num) hx).1
  have hr := (ATG.A.loopless_probe hq (by norm_num) (by norm_num) hy).1
  refine ⟨m,r,n,u,X,Y,p,q,hp,hq,?_,?_,px,py,lx,ly,he,
    ATG.A.collision_endpoints hp (by norm_num) (by norm_num) hq (by norm_num) (by norm_num) hx hy he⟩
  · intro j
    obtain ⟨i,hi⟩ := hl j
    exact ⟨i,fun e => hi (by simp [Matrix.map_apply,e])⟩
  · intro j
    obtain ⟨i,hi⟩ := hr j
    exact ⟨i,fun e => hi (by simp [Matrix.map_apply,e])⟩

/-- Corollary 5.3. Each known endpoint counts as one position. -/
theorem endpoints (k : ℕ) (B D : Finset ℚ) (hB : ∀ s ∈ B, s ∈ Set.Ioo (0 : ℚ) 1)
    (hD : D ⊆ {0,1}) :
    Identifies ((B ∪ D).image (fun s : ℚ => (s : ℝ))) (fun _ l => l ≤ k) ↔
      2*k ≤ B.card + D.card := by
  exact ATG.A.rational_endpoints k B D hB hD

/-- The smaller of two possible collision sizes. The second term uses the ceiling
of the ratio 3^(q-h) / 2^h, expressed by natural division. -/
def threshold (h q : ℕ) := min (2^q) (3^h * ((3^(q-h) + 2^h - 1) / 2^h))

/-- Theorem 1.2(ii). Sharp bound on each list size for one reduced rational sample. -/
theorem sharp_size (h q M : ℕ) (hh : 0 < h) (hq : h < q) (hc : h.Coprime q) :
    Identifies {(h : ℝ) / q} (fun n _ => n ≤ M) ↔ M < threshold h q := by
  exact ATG.A.sharp_size hh hq hc M

/-- At the threshold there are rational witnesses of equal size with just
one positive block each, allowing zero columns to equalize the sizes. -/
theorem first_collision (h q : ℕ) (hh : 0 < h) (hq : h < q) (_hc : h.Coprime q) :
    ∃ (r m u n : Bool → ℕ) (X : Matrix (Labels r) (Labels m) ℚ)
      (Y : Matrix (Labels u) (Labels n) ℚ) (p : Finset (Labels m) → ℝ) (v : Finset (Labels n) → ℝ),
      Optimal (X.map (Rat.castHom ℂ)) (1/2) p ∧ Optimal (Y.map (Rat.castHom ℂ)) (1/2) v ∧
      Fintype.card (Labels m) = threshold h q ∧ Fintype.card (Labels n) = threshold h q ∧
      (levels p).card = 1 ∧ (levels v).card = 1 ∧ levels p ≠ levels v ∧
      sample p ((h : ℝ) / q) = sample v ((h : ℝ) / q) := by
  obtain ⟨r,m,u,n,X,Y,p,v,hp,hv,_,e,f,d⟩ := ATG.A.threshold_collision hh hq true
  exact ⟨r,m,u,n,X,Y,p,v,hp,hv,f rfl,e,d⟩

/-- At one third, recovery works through seven columns and fails at eight. -/
theorem third_sample (M : ℕ) :
    threshold 1 3 = 8 ∧ (Identifies {(1 : ℝ)/3} (fun n _ => n ≤ M) ↔ M ≤ 7) := by
  exact ⟨ATG.A.third_threshold, ATG.A.third_probe M⟩

/-- Theorem 1.2(iii). A single sample works for all lists outside a
countable set of positions, with no bound on list size or block count. -/
theorem generic_position :
    Set.Countable {s : ℝ | ¬ Identifies {s} (fun _ _ => True)} := by
  refine Set.Countable.mono ?_ ATG.A.exceptional_probes
  intro s h hs
  exact h (ATG.A.single_position hs)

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
  have e : denominator = ATG.A.probeDen := by
    funext i
    induction i with
    | zero => rfl
    | succ i ih => rw [denominator,ATG.A.probeDen,ih]
  rw [e]
  exact ⟨ATG.A.probe_summable, ATG.A.explicit_probe_mem, ATG.A.explicit_irrational,
    ATG.A.single_position ATG.A.explicit_probe⟩

/-! ## Compatible prices on the Euclidean plane

The finite coefficient arrays, restriction, grouping and spectral laws
below follow OpenAI's SpectralBooks. Here the spectral point acts directly
on arrays. Monotonicity forces the same value on mutually restricting arrays.
-/

open scoped Classical NNReal

/-- A tensor with a finite basis on each of its legs. -/
structure SiteTensor (I : Type) where
  leg : I → Type
  finite : ∀ i, Fintype (leg i)
  coeff : (∀ i, leg i) → ℂ

attribute [instance] SiteTensor.finite

variable {I J : Type}

/-- Restriction applies one linear map per leg of Y to obtain X. -/
def Restricts [Fintype I] (X Y : SiteTensor I) : Prop :=
  ∃ M : ∀ i, X.leg i → Y.leg i → ℂ, ∀ x,
    X.coeff x = ∑ a, Y.coeff a * ∏ i, M i (x i) (a i)

/-- Group the legs at each site, taking the empty product for an unused site. -/
def group [Fintype I] (X : SiteTensor I) (σ : I → J) : SiteTensor J where
  leg j := (i : {i : I // σ i = j}) → X.leg i.1
  finite _ := inferInstance
  coeff x := X.coeff (fun i => x (σ i) ⟨i,rfl⟩)

/-- Tensor product with one pair of coordinates at each site. -/
def product (X Y : SiteTensor I) : SiteTensor I :=
  ⟨fun i => X.leg i × Y.leg i, fun _ => inferInstance,
    fun x => X.coeff (fun i => (x i).1) * Y.coeff (fun i => (x i).2)⟩

/-- Sum the coefficients that are sent to a given coordinate. -/
def push [Fintype I] (f : I → J) (c : I → ℂ) (y : J) : ℂ :=
  ∑ x, if f x = y then c x else 0

/-- Direct sum. Only the all-left and all-right blocks contribute. -/
def blocks [Fintype I] (X Y : SiteTensor I) : SiteTensor I :=
  ⟨fun i => X.leg i ⊕ Y.leg i, fun _ => inferInstance, fun z =>
    push (fun x i => Sum.inl (x i)) X.coeff z + push (fun y i => Sum.inr (y i)) Y.coeff z⟩

/-- A normalized, nonnegative spectral point on a fixed set of sites. -/
def Spectral [Fintype I] (f : SiteTensor I → ℝ≥0) : Prop :=
  f ⟨fun _ => PEmpty, fun _ => inferInstance, fun _ => 0⟩ = 0 ∧
  f ⟨fun _ => PUnit, fun _ => inferInstance, fun _ => 1⟩ = 1 ∧
  (∀ X Y, f (blocks X Y) = f X + f Y) ∧
  (∀ X Y, f (product X Y) = f X * f Y) ∧
  ∀ X Y, Restricts X Y → f X ≤ f Y

/-- The Euclidean plane with its usual metric. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- A common label shared by all legs. The wire uses two legs and two labels. -/
def diagonal (I A : Type) [Fintype A] : SiteTensor I :=
  ⟨fun _ => A, fun _ => inferInstance,
    fun x => ∑ a : A, if x = fun _ => a then 1 else 0⟩

/-- The binary wire costs its length. At each finite set of distinct sites,
a single positive scale and spectral point work for every array, including
collisions and trivial legs. The convention at the zero tensor is log 0 = 0. -/
structure System where
  price {I : Type} [Fintype I] (X : SiteTensor I) (x : I → Plane) : ℝ
  wire (x : Fin 2 → Plane) : price (diagonal (Fin 2) (Fin 2)) x = dist (x 0) (x 1)
  sites {J : Type} [Fintype J] [Nontrivial J] (e : J ↪ Plane) :
    ∃ (f : SiteTensor J → ℝ≥0) (c : ℝ), Spectral f ∧ 0 < c ∧
      ∀ {I : Type} [Fintype I] (X : SiteTensor I) (σ : I → J),
        price X (e ∘ σ) = c * Real.logb 2 (f (group X σ) : ℝ)

/-- One system together with an ordered unit equilateral triangle. -/
structure Placement where
  H : System
  x : Plane
  y : Plane
  z : Plane
  hxy : dist x y = 1
  hyz : dist y z = 1
  hxz : dist x z = 1

/-- Package three entries indexed by the vertices of a triangle. -/
abbrev three {A : Fin 3 → Sort _} (x : A 0) (y : A 1) (z : A 2) : (i : Fin 3) → A i
  | 0 => x
  | 1 => y
  | 2 => z

/-- Read a matrix in bits, placing its two labels at x and y and its columns at z. -/
def price (T : Placement) (Z : Matrix K E ℂ) : ℝ :=
  T.H.price (I := Fin 3)
    ⟨three (A := fun _ => Type) E E K,
      three (inferInstanceAs (Fintype E)) (inferInstanceAs (Fintype E)) (inferInstanceAs (Fintype K)),
      fun v => tensor Z (v 0) (v 1) (v 2)⟩ ![T.x,T.y,T.z]

/-- On the initial matrix allow every local evaluation with wire exponent
two thirds. Multiplicativity and a planar extension are both optional. -/
def LocalRules (f : Evaluation) : Prop :=
  (∀ {I J L U V W : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype U] [Fintype V] [Fintype W]
    (a : U → I → ℂ) (d : V → J → ℂ) (e : W → L → ℂ) (X : Tensor I J L),
    f (fun u v w => ∑ i, a u i * ∑ j, d v j * ∑ k, e w k * X i j k) ≤ f X) ∧
  (∀ {I J L U V W : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype U] [Fintype V] [Fintype W]
    (X : Tensor I J L) (Y : Tensor U V W), f (direct X Y) = f X + f Y) ∧
  ∀ (I : Type) [Fintype I] [DecidableEq I],
    f (fun i j : I => fun _ : Unit => if i = j then 1 else 0) = (Fintype.card I : ℝ) ^ (2/3 : ℝ)

/-- Bit price at the unit triangle, whose semiperimeter is three halves. -/
def bits (v : ℝ) := 3 / 2 * Real.logb 2 v

variable {r m : ℕ}

/-- Every ordered maximal minor is nonzero. -/
def Uniform (A : Matrix (Fin r) (Fin m) ℚ) : Prop :=
  ∀ e : Fin r ↪ Fin m, (A.submatrix id e).det ≠ 0

/-- Small real segments preserve the labelled signs and lie in an arbitrary
seminorm ball. Positive rational parameters also preserve the equal-weight
quantum price and yield rational uniform realizations. -/
def Nearby (A V : Matrix (Fin r) (Fin m) ℚ) : Prop :=
  ∀ N : Seminorm ℝ (Matrix (Fin r) (Fin m) ℝ), ∀ ε : ℝ, 0 < ε →
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧ (∃ t : ℚ, 0 < t ∧ (t:ℝ) < δ) ∧
      (∀ u : ℝ, 0 ≤ u → u < δ →
        let X := A.map (Rat.castHom ℝ)
        let Y := X + u • V.map (Rat.castHom ℝ)
        (∀ e : Fin r ↪ Fin m, 0 < (X.submatrix id e).det * (Y.submatrix id e).det) ∧
        N (Y - X) < ε) ∧
      ∀ t : ℚ, 0 < t → (t:ℝ) < δ → Uniform (A + t • V) ∧
        let Q : Evaluation := quantum (1/3) (1/3) (1/3)
        bits (Q (tensor (A.map (Rat.castHom ℂ)))) =
          bits (Q (tensor ((A + t • V).map (Rat.castHom ℂ))))

/-- Bounds in bits, including the stronger lower estimate of Section 10. -/
def Gap (a : ℕ) (d : ℝ) : Prop :=
  let n := 1 + ⌈((a:ℝ) + 4) / 3⌉₊
  let g := 0.18088 * (a:ℝ) - 3 / 2 - Real.logb 2 n
  d ∈ Set.Icc (bits ((2:ℝ) ^ (g / (3 / 2)) - 1)) ((a:ℝ) / 2) ∧
    0.15 * a - 5.8 < d ∧ (a = 64 → 5 < d)

/-- Compare against every nonempty family of placements and also compare
two independent placements, without any invariance under isometries. -/
def Separated (a : ℕ) (A V : Matrix (Fin r) (Fin m) ℚ) : Prop :=
  ∀ t : ℂ, t ≠ 0 →
    let X := A.map (Rat.castHom ℂ)
    let Y := X + t • V.map (Rat.castHom ℂ)
    tensor Y ≠ 0 ∧
    (∀ D : Placement → Prop, (∃ T, D T) →
      Gap a (sInf {z | ∃ T, D T ∧ z = price T Y} -
        sSup {z | ∃ f : Evaluation, LocalRules f ∧ z = bits (f (tensor X))})) ∧
    ∀ T U : Placement, Gap a (price T Y - price U X)

section Bridge

open OAI.LinearAlgebra.SpectralBooks.SiteTensor (Raw ofRaw)
open ATG.A.Network (Compatible PointSpectrum PlacedTriangle trianglePrices)

private def back (X : Raw.{0} I ℂ) : SiteTensor I := ⟨X.Leg,X.finiteLeg,X.coeff⟩

private def raw (X : SiteTensor I) : Raw.{0} I ℂ := ⟨X.leg,X.finite,X.coeff⟩

-- The local spectral point descends to the quotient by mutual restriction.
private def descend [Fintype I] [Nonempty I] (f : SiteTensor I → ℝ≥0)
    (hf : Spectral f) : PointSpectrum I := by
  have hm := hf.2.2.2.2
  refine ⟨Quotient.lift (fun X : Raw.{0} I ℂ => f (back X)) ?_,?_⟩
  · intro X Y h
    exact le_antisymm (hm _ _ h.1) (hm _ _ h.2)
  refine ⟨hf.1,hf.2.1,?_,?_,?_⟩
  · intro X Y
    exact Quotient.inductionOn₂ X Y fun U V => hf.2.2.1 (back U) (back V)
  · intro X Y
    exact Quotient.inductionOn₂ X Y fun U V => hf.2.2.2.1 (back U) (back V)
  · intro X Y
    exact Quotient.inductionOn₂ X Y fun U V => hm (back U) (back V)

private def liftSystem (H : System) : Compatible where
  price X x := H.price (back X) x
  wire := H.wire
  sites := by
    intro J _ _ e
    obtain ⟨f,c,hf,hc,h⟩ := H.sites e
    exact ⟨descend f hf,c,hc,fun X σ => h (back X) σ⟩

-- Conversely, evaluate a quotient point on the class of each array.
private def unpackSystem (H : Compatible) : System where
  price X x := H.price (raw X) x
  wire := H.wire
  sites := by
    intro J _ _ e
    obtain ⟨f,c,hc,h⟩ := H.sites e
    refine ⟨fun X => f.val (ofRaw (raw X)),c,?_,hc,fun X σ => h (raw X) σ⟩
    exact ⟨f.property.1,f.property.2.1,fun X Y => f.property.2.2.1 (ofRaw (raw X)) (ofRaw (raw Y)),
      fun X Y => f.property.2.2.2.1 (ofRaw (raw X)) (ofRaw (raw Y)),
      fun X Y => f.property.2.2.2.2 (ofRaw (raw X)) (ofRaw (raw Y))⟩

private def place (T : Placement) : PlacedTriangle :=
  ⟨liftSystem T.H,T.x,T.y,T.z,T.hxy,T.hyz,T.hxz⟩

private theorem price_eq (T : Placement) (Z : Matrix (Fin r) (Fin m) ℂ) :
    (place T).read (ATG.A.columns Z) = price T Z := by
  rfl

private theorem family_eq (D : Placement → Prop) (Z : Matrix (Fin r) (Fin m) ℂ) :
    trianglePrices (fun U => ∃ T, D T ∧ U = place T) Z =
      {z | ∃ T, D T ∧ z = price T Z} := by
  ext z
  constructor
  · rintro ⟨_,⟨T,hT,rfl⟩,hz⟩
    exact ⟨T,hT,hz.trans (price_eq T Z)⟩
  · rintro ⟨T,hT,rfl⟩
    exact ⟨place T,⟨T,hT,rfl⟩,(price_eq T Z).symm⟩

private theorem nearby_of_close {A V : Matrix (Fin r) (Fin m) ℚ}
    (hr : 0 < r) (hrm : r ≤ m) (hA : ATG.A.Uniform A) (hV : ATG.A.ClosePencil A V) :
    Nearby A V := by
  intro N ε hε
  have hN (u : ℝ) (h : 0 ≤ u) : N (u • ATG.A.extend ℝ V) = u * N (ATG.A.extend ℝ V) := by
    rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg h]
  obtain ⟨δ,hδ,hle,hex,hs,hu⟩ := hV N hN ε hε
  refine ⟨δ,hδ,hle,hex,hs,?_⟩
  intro t ht ht'
  have hb := hu t ht ht'
  refine ⟨(ATG.A.uniform_extend_iff ℂ _).mp hb,?_⟩
  rw [quantum_eq]
  exact ATG.A.quantum_uniform_no_gap hr hrm ((ATG.A.uniform_extend_iff ℂ A).mpr hA) hb

end Bridge

/-- Theorem 1.3. Planar systems exist. Choose A and V once per size before
the seminorm, tolerance, complex parameter and family of placements.
The family may depend on the parameter. -/
theorem planar_gap (a : ℕ) (ha : 39 ≤ a) :
    Nonempty Placement ∧ (∃ f : Evaluation, LocalRules f) ∧
    ∃ A V : Matrix (Fin (2 ^ (64*a))) (Fin (2 ^ (65*a))) ℚ,
      Uniform A ∧ Nearby A V ∧ Separated a A V := by
  obtain ⟨_,⟨T⟩,A,V,hA,hV,hu,_,_,h⟩ := ATG.A.Network.uniform_separation a ha
  obtain ⟨f,hf,_,_⟩ := T.local_value
  obtain ⟨hr,hrm,_,_⟩ := ATG.A.power_sizes 64 a
  refine ⟨⟨⟨unpackSystem T.H,T.x,T.y,T.z,T.hxy,T.hyz,T.hxz⟩⟩,⟨f,hf⟩,
    A,V,hA,nearby_of_close hr hrm hA hV,?_⟩
  intro t ht
  refine ⟨(hu (fun _ => True) ⟨T,trivial⟩ t ht).1,?_,?_⟩
  · rintro D ⟨U,hU⟩
    rw [← family_eq]
    exact (hu (fun W => ∃ X, D X ∧ W = place X) ⟨place U,U,hU,rfl⟩ t ht).2
  · intro U W
    rw [← price_eq,← price_eq]
    exact (h t ht).1 (place U) (place W)

end ATGReview.A
