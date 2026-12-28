module

public import ATG.B.Golden
public import ATG.B.Components
public import ATG.Types.Selection
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Linarith

/-! Independent acceptance at opposite endpoints, targeting a fixed induced path. -/

@[expose] public section
noncomputable section

namespace ATG.B

open ATG.Types Real Finset
open scoped goldenRatio Classical

variable {I J : Type*} {G : I → J → Prop}

abbrev Edge (G : I → J → Prop) := {e : I × J // G e.1 e.2}

def row (e : Edge G) : I := e.val.1
def col (e : Edge G) : J := e.val.2

/-- The unnormalised law on success under two independent endpoint tests. -/
def accepted (p : Edge G → ℝ) (a : I → ℝ) (d : J → ℝ) (e : Edge G) : ℝ :=
  p e * a (row e) * d (col e)

def Valid (a : I → ℝ) : Prop := ∀ i, a i ∈ Set.Icc (0 : ℝ) 1

/-- Give the central endpoint its marginal divided by φ, the leaf its full
marginal and all other vertices zero. -/
def gate (u : I → ℝ) (i k x : I) : ℝ :=
  if x = i then u i * φ⁻¹ else if x = k then u k else 0

def peak (u : I → ℝ) (i k : I) : ℝ := max (u i * φ⁻¹) (u k)

variable [Fintype I] [Fintype J]

theorem peak_valid {u : I → ℝ} (hu : u ∈ laws I) (i k : I) :
    peak u i k ∈ Set.Icc (0 : ℝ) 1 := by
  exact ⟨le_max_of_le_right (hu.1 k),
    max_le ((mul_le_of_le_one_right (hu.1 i)
      (inv_lt_one_of_one_lt₀ one_lt_goldenRatio).le).trans (law_le_one hu i)) (law_le_one hu k)⟩

theorem peak_lt_one {u : I → ℝ} (hu : u ∈ laws I)
    {i k : I} (hi : 0 < u i) (hk : i ≠ k) : peak u i k < 1 := by
  have h : (∑ a ∈ ({i,k} : Finset I), u a) ≤ ∑ a, u a :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun a _ _ => hu.1 a
  rw [sum_pair hk, hu.2] at h
  exact max_lt ((mul_lt_of_lt_one_right hi (inv_lt_one_of_one_lt₀ one_lt_goldenRatio)).trans_le
    (law_le_one hu i)) (by linarith)

theorem gate_le {u : I → ℝ} (hu : u ∈ laws I) (i k : I) (x : I) :
    gate u i k x ∈ Set.Icc 0 (peak u i k) := by
  unfold gate
  split
  · exact ⟨mul_nonneg (hu.1 i) (inv_pos.mpr goldenRatio_pos).le, le_max_left _ _⟩
  · split
    · exact ⟨hu.1 k, le_max_right _ _⟩
    · exact ⟨le_rfl, (peak_valid hu i k).1⟩

theorem gate_valid {u : I → ℝ} (hu : u ∈ laws I) (i k : I) : Valid (gate u i k) :=
  fun x => ⟨(gate_le hu i k x).1, (gate_le hu i k x).2.trans (peak_valid hu i k).2⟩

theorem scaled_valid {u : I → ℝ} (hu : u ∈ laws I) {i k : I} (h : 0 < peak u i k) :
    Valid (fun x => gate u i k x / peak u i k) :=
  fun x => ⟨div_nonneg (gate_le hu i k x).1 h.le, (div_le_one h).mpr (gate_le hu i k x).2⟩

namespace Corner

variable (c : Corner G)

def mid : Edge G := ⟨(c.i, c.j), c.centre⟩
def armL : Edge G := ⟨(c.k, c.j), c.left⟩
def armR : Edge G := ⟨(c.i, c.l), c.right⟩

/-- The law on the ambient graph supported on the specified three edges. -/
def target (e : Edge G) : ℝ :=
  (if e = c.mid then gold 0 else 0) +
  (if e = c.armL then gold 1 else 0) +
  (if e = c.armR then gold 2 else 0)

omit [Fintype I] [Fintype J] in
theorem target_values : c.target c.mid = gold 0 ∧ c.target c.armL = gold 1 ∧
    c.target c.armR = gold 2 := by
  obtain ⟨hi, hj⟩ := c.distinct
  simp [target, mid, armL, armR, hi, hj, Ne.symm hi, Ne.symm hj]

theorem target_mem : c.target ∈ laws (Edge G) := by
  constructor
  · intro e
    unfold target
    have := gold_pos 0
    have := gold_pos 1
    have := gold_pos 2
    split_ifs <;> positivity
  · have hs := gold_mem.2
    rw [Fin.sum_univ_three] at hs
    simpa [target, sum_add_distrib, add_assoc] using hs

theorem sum_target (t : ℝ) : (∑ e, t * c.target e) = t := by
  rw [← mul_sum, c.target_mem.2, mul_one]

variable {p : Edge G → ℝ}

def leftGate (p : Edge G → ℝ) := gate (marginal row p) c.i c.k
def rightGate (p : Edge G → ℝ) := gate (marginal col p) c.j c.l
def leftPeak (p : Edge G → ℝ) := peak (marginal row p) c.i c.k
def rightPeak (p : Edge G → ℝ) := peak (marginal col p) c.j c.l

def base (p : Edge G → ℝ) := φ * exp (-2 * score row col p)

theorem base_pos (p : Edge G → ℝ) : 0 < base p :=
  mul_pos goldenRatio_pos (exp_pos _)

theorem gate_values (p : Edge G → ℝ) :
    c.leftGate p c.i = marginal row p c.i * φ⁻¹ ∧
    c.leftGate p c.k = marginal row p c.k ∧
    c.rightGate p c.j = marginal col p c.j * φ⁻¹ ∧
    c.rightGate p c.l = marginal col p c.l := by
  simp [leftGate, rightGate, gate, Ne.symm c.distinct.1, Ne.symm c.distinct.2]

/-- Every edge off the path is rejected since the fourth corner is absent. -/
theorem off_path (p : Edge G → ℝ) {e : Edge G}
    (h0 : e ≠ c.mid) (h1 : e ≠ c.armL) (h2 : e ≠ c.armR) :
    accepted p (c.leftGate p) (c.rightGate p) e = 0 := by
  obtain ⟨⟨x,y⟩, he⟩ := e
  by_cases hi : x = c.i
  · subst x
    have hj : y ≠ c.j := fun h => h0 (Subtype.ext (by simp [mid, h]))
    have hl : y ≠ c.l := fun h => h2 (Subtype.ext (by simp [armR, h]))
    simp [accepted, rightGate, gate, col, hj, hl]
  by_cases hk : x = c.k
  · subst x
    have hj : y ≠ c.j := fun h => h1 (Subtype.ext (by simp [armL, h]))
    have hl : y ≠ c.l := fun h => c.missing (h ▸ (show G c.k y from he))
    simp [accepted, rightGate, gate, col, hj, hl]
  simp [accepted, leftGate, gate, row, hi, hk]

theorem filter_base (hp : p ∈ laws (Edge G)) (hm : IsMaxOn (score row col) (laws (Edge G)) p) :
    ∀ e, accepted p (c.leftGate p) (c.rightGate p) e = base p * c.target e := by
  intro e
  obtain ⟨hl, hl', hr, hr'⟩ := c.gate_values p
  obtain ⟨h0, h1, h2⟩ := c.target_values
  have hw := (optimizer_weights row col hp hm e).2
  rw [base, ← hw, weight]
  have hφ := goldenRatio_ne_zero
  by_cases h : e = c.mid
  · subst e
    rw [h0, accepted]
    change p c.mid * c.leftGate p c.i * c.rightGate p c.j =
      φ * (p c.mid * marginal row p c.i * marginal col p c.j) * φ⁻¹ ^ 3
    rw [hl, hr]
    field_simp
  by_cases h' : e = c.armL
  · subst e
    rw [h1, accepted]
    change p c.armL * c.leftGate p c.k * c.rightGate p c.j =
      φ * (p c.armL * marginal row p c.k * marginal col p c.j) * φ⁻¹ ^ 2
    rw [hl', hr]
    field_simp
  by_cases h'' : e = c.armR
  · subst e
    rw [h2, accepted]
    change p c.armR * c.leftGate p c.i * c.rightGate p c.l =
      φ * (p c.armR * marginal row p c.i * marginal col p c.l) * φ⁻¹ ^ 2
    rw [hl, hr']
    field_simp
  simp [c.off_path p h h' h'', target, h, h', h'']

def best (p : Edge G → ℝ) : ℝ := base p / (c.leftPeak p * c.rightPeak p)

/-- Attainable success masses for the *fixed* labelled copy. -/
def attainable (p : Edge G → ℝ) : Set ℝ :=
  {t | 0 < t ∧ ∃ a d, Valid a ∧ Valid d ∧ ∀ e, accepted p a d e = t * c.target e}

theorem base_attainable (hp : p ∈ laws (Edge G))
    (hm : IsMaxOn (score row col) (laws (Edge G)) p) : base p ∈ c.attainable p :=
  ⟨base_pos _, c.leftGate p, c.rightGate p, gate_valid (marginal_mem row hp) _ _,
    gate_valid (marginal_mem col hp) _ _, c.filter_base hp hm⟩

theorem peak_pos (hp : p ∈ laws (Edge G)) (hm : IsMaxOn (score row col) (laws (Edge G)) p) :
    0 < c.leftPeak p ∧ 0 < c.rightPeak p := by
  have h (e : Edge G) := (optimizer_weights row col hp hm e).1
  exact ⟨lt_max_of_lt_right ((h c.armL).trans_le (le_marginal row hp c.armL)),
    lt_max_of_lt_right ((h c.armR).trans_le (le_marginal col hp c.armR))⟩

theorem best_attainable (hp : p ∈ laws (Edge G))
    (hm : IsMaxOn (score row col) (laws (Edge G)) p) : c.best p ∈ c.attainable p := by
  obtain ⟨hl, hr⟩ := c.peak_pos hp hm
  refine ⟨div_pos (base_pos _) (mul_pos hl hr), fun x => c.leftGate p x / c.leftPeak p,
    fun y => c.rightGate p y / c.rightPeak p, scaled_valid (marginal_mem row hp) hl,
    scaled_valid (marginal_mem col hp) hr, ?_⟩
  intro e
  calc
    _ = accepted p (c.leftGate p) (c.rightGate p) e / (c.leftPeak p * c.rightPeak p) := by
        unfold accepted
        ring
    _ = _ := by rw [c.filter_base hp hm, best]; ring

/-- Matching the three products forces the fourth, even though the fourth
pair itself is absent from the graph. -/
theorem fourth_product {t b x y z w a d f g : ℝ} (h : 0 < t * (x*z))
    (h0 : t * (x*z) = b * (a*f)) (h1 : t * (y*z) = b * (d*f))
    (h2 : t * (x*w) = b * (a*g)) : t * (y*w) = b * (d*g) := by
  apply mul_right_cancel₀ h.ne'
  calc
    _ = t * (y*z) * (t * (x*w)) := by ring
    _ = _ := by rw [h1, h2, h0]; ring

theorem best_bound (hp : p ∈ laws (Edge G)) (hm : IsMaxOn (score row col) (laws (Edge G)) p)
    {t : ℝ} (ht : t ∈ c.attainable p) : t ≤ c.best p := by
  obtain ⟨ht, a, d, ha, hd, had⟩ := ht
  have cross (e : Edge G) :
      t * (c.leftGate p (row e) * c.rightGate p (col e)) =
      base p * (a (row e) * d (col e)) := by
    apply mul_left_cancel₀ (optimizer_weights row col hp hm e).1.ne'
    calc
      _ = t * accepted p (c.leftGate p) (c.rightGate p) e := by unfold accepted; ring
      _ = base p * accepted p a d e := by rw [c.filter_base hp hm, had]; ring
      _ = _ := by unfold accepted; ring
  have hmissing :
      t * (c.leftGate p c.k * c.rightGate p c.l) = base p * (a c.k * d c.l) := by
    have hmid := (optimizer_weights row col hp hm c.mid).1
    have hL : 0 < marginal row p c.i := hmid.trans_le (le_marginal row hp c.mid)
    have hR : 0 < marginal col p c.j := hmid.trans_le (le_marginal col hp c.mid)
    have hpos : 0 < t * (c.leftGate p c.i * c.rightGate p c.j) := by
      rw [(c.gate_values p).1, (c.gate_values p).2.2.1]
      have := goldenRatio_pos
      positivity
    exact fourth_product hpos (cross c.mid) (cross c.armL) (cross c.armR)
  have hb (x : I) (y : J) : base p * (a x * d y) ≤ base p :=
    mul_le_of_le_one_right (base_pos _).le
      ((mul_le_of_le_one_right (ha x).1 (hd y).2).trans (ha x).2)
  obtain ⟨hl, hr⟩ := c.peak_pos hp hm
  rw [best, le_div_iff₀ (mul_pos hl hr)]
  obtain ⟨h0,h1,h2,h3⟩ := c.gate_values p
  unfold leftPeak rightPeak peak
  rw [← h0, ← h1, ← h2, ← h3]
  rcases max_choice (c.leftGate p c.i) (c.leftGate p c.k) with h|h <;>
    rcases max_choice (c.rightGate p c.j) (c.rightGate p c.l) with h'|h' <;> rw [h, h']
  · exact (cross c.mid).trans_le (hb _ _)
  · exact (cross c.armR).trans_le (hb _ _)
  · exact (cross c.armL).trans_le (hb _ _)
  · exact hmissing.trans_le (hb _ _)

theorem strict_gain (hp : p ∈ laws (Edge G))
    (hm : IsMaxOn (score row col) (laws (Edge G)) p) : base p < c.best p := by
  obtain ⟨hl, hr⟩ := c.peak_pos hp hm
  have he := (optimizer_weights row col hp hm c.mid).1
  have hl' : c.leftPeak p < 1 :=
    peak_lt_one (marginal_mem row hp) (he.trans_le (le_marginal row hp c.mid)) c.distinct.1
  have hr' : c.rightPeak p < 1 :=
    peak_lt_one (marginal_mem col hp) (he.trans_le (le_marginal col hp c.mid)) c.distinct.2
  exact (lt_div_iff₀ (mul_pos hl hr)).mpr (mul_lt_of_lt_one_right (base_pos p)
    ((mul_lt_of_lt_one_right hl hr').trans hl'))

theorem sharp (hp : p ∈ laws (Edge G)) (hm : IsMaxOn (score row col) (laws (Edge G)) p) :
    IsGreatest (c.attainable p) (c.best p) ∧ base p < c.best p :=
  ⟨⟨c.best_attainable hp hm, fun _ ht => c.best_bound hp hm ht⟩,
    c.strict_gain hp hm⟩

theorem attainable_mass (hp : p ∈ laws (Edge G)) {t : ℝ} (ht : t ∈ c.attainable p) :
    t ≤ 1 ∧ ∃ a d, Valid a ∧ Valid d ∧ (∑ e, accepted p a d e) = t ∧
      ∀ e, accepted p a d e / t = c.target e := by
  obtain ⟨ht, a, d, ha, hd, had⟩ := ht
  have he : (∑ e, accepted p a d e) = t := by simp only [had, c.sum_target]
  refine ⟨?_, a, d, ha, hd, he, ?_⟩
  · rw [← he, ← hp.2]
    apply sum_le_sum
    intro e _
    exact (mul_le_of_le_one_right (mul_nonneg (hp.1 e) (ha _).1) (hd _).2).trans
      (mul_le_of_le_one_right (hp.1 e) (ha _).2)
  · intro e
    rw [had, mul_div_cancel_left₀ _ ht.ne']

/-- The best local survival probability also multiplies any nonnegative
function separately concave under changes to either endpoint marginal. -/
theorem transfer (hp : p ∈ laws (Edge G))
    (hm : IsMaxOn (score row col) (laws (Edge G)) p) {F : (Edge G → ℝ) → ℝ}
    (hF : ∀ w ∈ laws (Edge G), 0 ≤ F w) (hl : MarginalConcave row F)
    (hr : MarginalConcave col F) :
    c.best p * F c.target ≤ F p := by
  obtain ⟨ht, a, d, ha, hd, h⟩ := c.best_attainable hp hm
  exact two_tests hp ha hd c.target_mem ht h hF hl hr

/-- A positive value at the specified path law forces a strict increase
over the maximum of the entropy benchmark. -/
theorem positive_gap (hp : p ∈ laws (Edge G))
    (hm : IsMaxOn (score row col) (laws (Edge G)) p) {F : (Edge G → ℝ) → ℝ}
    (hF : ∀ w ∈ laws (Edge G), 0 ≤ F w) (hl : MarginalConcave row F)
    (hr : MarginalConcave col F) (hpos : 0 < F c.target) :
    score row col p + base p * F c.target < score row col p + F p :=
  add_lt_add_right
    ((mul_lt_mul_of_pos_right (c.strict_gain hp hm) hpos).trans_le (c.transfer hp hm hF hl hr)) _

end Corner

end ATG.B
