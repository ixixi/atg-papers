module

public import ATG.A.Benchmark

/-! The two extremal cases of the quantum entropy formula needed here
are the dimension ceiling and equality on a tensor with scalar marginal matrices.
Both follow from ATG.A.CVZ.equal_weight_data. -/

@[expose] public section
noncomputable section
namespace ATG.A

open scoped ComplexConjugate

def Mixed {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    [DecidableEq I] [DecidableEq J] [DecidableEq K] (X : Triple I J K) : Prop :=
  ∃ x y z : ℝ, 0 < x ∧ 0 < y ∧ 0 < z ∧
    (∀ i u, (∑ j, ∑ k, X i j k * conj (X u j k)) = x * delta i u) ∧
    (∀ j v, (∑ i, ∑ k, X i j k * conj (X i v k)) = y * delta j v) ∧
    (∀ k w, (∑ i, ∑ j, X i j k * conj (X i j w)) = z * delta k w)

def QuantumData (f : Evaluation) : Prop :=
  MonotoneLocal f ∧ AdditiveBlocks f ∧ Multiplicative f ∧ DimensionBound f ∧
  (∀ {I J K : Type} [Fintype I] [Fintype J] [Fintype K], f (0 : Triple I J K) = 0) ∧
  (∀ {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    [DecidableEq I] [DecidableEq J] [DecidableEq K] [Nonempty I] [Nonempty J] [Nonempty K]
    (X : Triple I J K), Mixed X →
      ((Fintype.card I : ℝ) * Fintype.card J * Fintype.card K) ^ (1 / 3 : ℝ) ≤ f X)

theorem mixed_wire (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] :
    Mixed (wire I) := by
  refine ⟨1, 1, Fintype.card I, by norm_num, by norm_num, by exact_mod_cast Fintype.card_pos,
    ?_, ?_, ?_⟩
  · intro i u
    simp [wire, delta]
  · intro j v
    simp [wire, delta, eq_comm]
  · intro k w
    simp [wire, delta]

theorem quantum_local {f : Evaluation} (hq : QuantumData f) : LocalRules f := by
  obtain ⟨hm, ha, -, hd, hz, he⟩ := hq
  refine ⟨hm, ha, ?_⟩
  intro I hI hdec
  cases isEmpty_or_nonempty I with
  | inl h =>
    have hw : wire I = 0 := funext fun i => isEmptyElim i
    rw [hw, hz]
    simp [Real.zero_rpow (by norm_num : (2:ℝ) / 3 ≠ 0)]
  | inr h =>
    have hw := le_antisymm (hd (wire I)) (he _ (mixed_wire I))
    rw [hw, Fintype.card_unit, Nat.cast_one, mul_one, ← sq, ← Real.rpow_natCast_mul
      (by positivity : 0 ≤ (Fintype.card I:ℝ))]
    norm_num

theorem quantum_benchmark {r m : ℕ} (hr : 0 < r) (h : r ≤ m) {f : Evaluation}
    (hq : QuantumData f) (hc : CopyLaw f)
    {Z : Matrix (Fin r) (Fin m) ℂ} (hz : Uniform Z) :
    bits (f (columns Z)) = baseline r m :=
  uniform_quantum hr h (quantum_local hq) hq.2.2.1 hc hq.2.2.2.1 hz

end ATG.A
