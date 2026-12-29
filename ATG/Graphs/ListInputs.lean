module

public import ATG.Graphs.BinaryLimit

/-! Nonzero lists and column multiplicities in the orbit and cycle comparisons. -/

@[expose] public section
noncomputable section
namespace ATG.Graphs

open ATG.A ATG.Types Filter Topology Real Finset Equiv
open scoped Classical

variable {B W I J K L : Type} [Fintype B] [Fintype W] [Fintype I] [Fintype J]
  [Fintype K] [Fintype L] [DecidableEq I] [DecidableEq J] [DecidableEq B]
  [DecidableEq W] {f : Evaluation}

omit [DecidableEq J] in
theorem nonzero_list (hf : LocalRules f) (hm : Multiplicative f) {X : Matrix J I ℂ}
    (hx : X ≠ 0) : 0 < f (listTensor X) := by
  apply lt_of_lt_of_le zero_lt_one (weighted_pos (original_weight.mpr ⟨hf,hm⟩) ?_)
  intro h
  apply hx
  ext j i
  simpa [listTensor] using congrFun (congrFun (congrFun h i) i) j

theorem multiplicity_cover [Nonempty B] [Nonempty W] (hf : LocalRules f) (hm : Multiplicative f)
    (X : Matrix L J ℂ) (Y : Matrix K I ℂ) (hx : X ≠ 0) (hy : Y ≠ 0)
    (u : I × B → J) (hu : ∀ j, tally u j ≤ Fintype.card W)
    (a : I × B → ℂ) (S : B → K → L → ℂ)
    (h : ∀ i b k, a (i,b) * ∑ z, S b k z * X z (u (i,b)) = Y k i) :
    bits (f (listTensor Y)) + logb 2 (Fintype.card B) ≤
      bits (f (listTensor X)) + logb 2 (Fintype.card W) := by
  have hb (j : J) : Nonempty ({z // u z = j} ↪ W) :=
    Function.Embedding.nonempty_of_card_le (by rw [← tally_card]; exact hu j)
  let e := fun j => Classical.choice (hb j)
  let c (z : I × B) := (u z,e (u z) ⟨z,rfl⟩)
  have hi : Function.Injective c := by
    intro z z' he
    have h₁ := congrArg Prod.fst he
    have h₂ : e (u z) ⟨z,rfl⟩ = e (u z') ⟨z',rfl⟩ := congrArg Prod.snd he
    have hv (j : J) (hj : u z' = j) : e j ⟨z',hj⟩ = e (u z') ⟨z',rfl⟩ := by
      subst j
      rfl
    have hh := hv (u z) h₁.symm
    exact congrArg Subtype.val ((e _).injective (h₂.trans hh.symm))
  exact covered_columns hf hm X Y c hi a S h (nonzero_list hf hm hx) (nonzero_list hf hm hy)

variable {m n : ℕ} [NeZero m]

theorem nonzero_transfer [Nonempty I] [Nonempty J] (hf : LocalRules f) (hm : Multiplicative f)
    (s : J → ZMod m) (hs : Function.Injective (frequency (n:=n) s))
    (X : Matrix J I ℂ) (hx : X ≠ 0) (hn : 0 < n) :
    3/2 * logb 2 m + bits (f (listTensor X)) - logb 2 (Fintype.card I) -
      (3/2 * Fintype.card I * logb 2 m) / n ≤ bits (f (circulant s)) := by
  rw [sub_le_comm,le_div_iff₀ (by positivity)]
  linarith only [transmit hf hm s hs X (nonzero_list hf hm hx)]

theorem binary_orbit [Nonempty I] (hf : System f) (hm : 2 ≤ m)
    (X : Matrix (ZMod 2) I ℂ) (hx : X ≠ 0) :
    bits (f (listTensor X)) - logb 2 (Fintype.card I) -
      (3/2 * Fintype.card I * logb 2 m) / ((m:ℝ)-1) ≤
      bits (f (listTensor (orbitList (bitStep m)))) - logb 2 m := by
  have h := binary_cost hf (n:=m-1) (m:=m) (by omega) X
    (nonzero_list hf.1.1 hf.1.2.1 hx)
  have hl : 0 < log 2 := log_pos (by norm_num)
  have he : log 2 * logb 2 m = log m := by rw [logb,mul_div_cancel₀ _ hl.ne']
  rw [cycleGain,cycleFee_eq,discrepancy,stepFee,Nat.cast_sub (by omega),Nat.cast_one] at h
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  rw [sub_le_comm,le_div_iff₀ (by linarith)]
  apply le_of_mul_le_mul_left _ hl
  linear_combination h + ((m:ℝ)-1-3/2*Fintype.card I)*he

theorem binary_nonzero [Nonempty I] (hf : System f) {g : ℝ}
    (hg : Tendsto (cycleGain (middle f)) atTop (𝓝 g))
    (X : Matrix (ZMod 2) I ℂ) (hx : X ≠ 0) :
    log 2 * (bits (f (listTensor X)) - logb 2 (Fintype.card I) - 1/2) ≤ g :=
  binary_limit hf hg X (nonzero_list hf.1.1 hf.1.2.1 hx)

end ATG.Graphs
