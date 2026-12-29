module

public import ATG.Graphs.Fourier

/-! The cyclic frequencies distinguish all monomials of bounded degree
in each individual column. This permits simultaneous interpolation at
one node per column, even for a list with repeated or zero entries. -/

@[expose] public section
noncomputable section
namespace ATG.Graphs

open ATG.A Finset Real

variable {m n : ℕ} [NeZero m] {I J : Type} [Fintype I] [Fintype J]
  [DecidableEq I] [DecidableEq J] {f : Evaluation}

def frequency (s : J → ZMod m) (c : J → Fin (n+1)) : ZMod m :=
  ∑ j, (c j).val • s j

def multiplicity (x : Fin n → I) (z : Fin n → J) (i : I) (j : J) : Fin (n+1) :=
  ⟨((univ.filter fun t => x t = i).filter fun t => z t = j).card, by
    apply Nat.lt_succ_of_le
    simpa using card_le_univ ((univ.filter fun t => x t = i).filter fun t => z t = j)⟩

theorem group_word (X : Matrix J I ℂ) (x : Fin n → I) (z : Fin n → J) :
    wordList n X z x =
      ∏ i, ∏ j, X j i ^ (multiplicity x z i j).val := by
  rw [wordList, Matrix.of_apply, ← Finset.prod_fiberwise univ x (fun t => X (z t) (x t))]
  refine prod_congr rfl fun i _ => ?_
  have he := prod_fiberwise' (univ.filter fun t => x t = i) z (fun j => X j i)
  simp only [prod_const, multiplicity] at he ⊢
  rw [he]
  exact prod_congr rfl fun t ht => congrArg (X (z t)) (mem_filter.mp ht).2

theorem phase_mul_sum (s : J → ZMod m) (c : J → Fin (n+1)) (v : ZMod m) :
    phase (v * frequency s c) = ∏ j, phase (v * s j) ^ (c j).val := by
  have ha (r : Finset J) :
      phase (v * ∑ j ∈ r, (c j).val • s j) = ∏ j ∈ r, phase (v * s j) ^ (c j).val := by
    induction r using Finset.induction_on with
    | empty => simp
    | @insert j r hj ih =>
      rw [sum_insert hj, prod_insert hj, mul_add, phase_add, ih]
      congr 1
      generalize (c j).val = q
      induction q with
      | zero => simp
      | succ q h => rw [succ_nsmul, mul_add, phase_add, h, pow_succ]
  exact ha univ

theorem interpolate_list (s : J → ZMod m) (hs : Function.Injective (frequency (n:=n) s))
    (X : Matrix J I ℂ) :
    ∃ W : (I → ZMod m) → ℂ,
      coordinates n (listTensor X) =
        ∑ a, W a • coordinates n (listTensor (sampleList s a)) := by
  have hw (i : I) := interpolation _ hs (fun c => ∏ j, X j i ^ (c j).val)
  choose w hw using hw
  refine ⟨fun a => ∏ i, w i (a i), ?_⟩
  funext x y z
  rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_apply]
  simp only [← wordList_tensor, Pi.smul_apply, smul_eq_mul, listTensor]
  by_cases h : x = y
  · subst y
    simp only [ite_true, group_word]
    simp_rw [← hw]
    rw [Fintype.prod_sum]
    apply sum_congr rfl
    intro a _
    simp only [phase_mul_sum, prod_mul_distrib, sampleList, Matrix.of_apply]
  simp [h]

theorem sample_bound [Nonempty I] [Nonempty J] (hf : LocalRules f) (hp : Multiplicative f)
    (s : J → ZMod m) (hs : Function.Injective (frequency (n:=n) s))
    (X : Matrix J I ℂ) (hx : 0 < f (listTensor X)) :
    ∃ a : I → ZMod m,
      n * bits (f (listTensor X)) ≤
        (3/2:ℝ) * Fintype.card I * logb 2 m + n * bits (f (listTensor (sampleList s a))) := by
  obtain ⟨w,hw⟩ := interpolate_list s hs X
  obtain ⟨a, -, ha⟩ := exists_max_image univ
    (fun a : I → ZMod m => f (listTensor (sampleList s a))) univ_nonempty
  refine ⟨a,?_⟩
  have ht : f (listTensor X) ^ n ≤
      (m:ℝ) ^ Fintype.card I * f (listTensor (sampleList s a)) ^ n := by
    rw [← power_value hf hp, hw]
    apply (price_sum_le hf.1 hf.2.1 hf.2.2 _ _).trans
    calc
      _ ≤ ∑ _b : I → ZMod m, f (listTensor (sampleList s a)) ^ n := by
        apply sum_le_sum
        intro b hb
        by_cases e : w b = 0
        · rw [e, zero_smul, zero_price hf.1 hf.2.2]
          exact (pow_pos (phase_positive hf s a) _).le
        rw [scale_eq hf.1 _ e, power_value hf hp]
        exact pow_le_pow_left₀ (phase_positive hf s b).le (ha _ hb) _
      _ = _ := by simp [ZMod.card]
  have hh := logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (pow_pos hx n) ht
  have hm : (0:ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have hy := phase_positive hf s a
  rw [logb_mul (by positivity) (by positivity), logb_pow, logb_pow, logb_pow] at hh
  unfold bits
  linarith

theorem transmit [Nonempty I] [Nonempty J] (hf : LocalRules f) (hp : Multiplicative f)
    (s : J → ZMod m) (hs : Function.Injective (frequency (n:=n) s))
    (X : Matrix J I ℂ) (hx : 0 < f (listTensor X)) :
    n * (bits (f (listTensor X)) - logb 2 (Fintype.card I) + (3/2:ℝ)*logb 2 m) ≤
      (3/2:ℝ) * Fintype.card I * logb 2 m + n * bits (f (circulant s)) := by
  obtain ⟨a, ha⟩ := sample_bound hf hp s hs X hx
  have h₁ := mul_le_mul_of_nonneg_left (orbit_cover hf hp s a) (Nat.cast_nonneg (α:=ℝ) n)
  have h₂ := mul_le_mul_of_nonneg_left (circulant_bound hf hp s) (Nat.cast_nonneg (α:=ℝ) n)
  linarith

end ATG.Graphs
