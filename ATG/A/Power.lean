module

public import ATG.A.Local

/-! Grouped tensor powers of rational directions and their bit prices. -/

@[expose] public section
noncomputable section
namespace ATG.A

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] {f : Evaluation}

def coordinates (a : ℕ) (X : Triple I J K) :
    Triple (Fin a → I) (Fin a → J) (Fin a → K) :=
  fun i j k => ∏ z, X (i z) (j z) (k z)

theorem power_value (hf : LocalRules f) (hp : Multiplicative f)
    (a : ℕ) (X : Triple I J K) : f (coordinates a X) = (f X) ^ a := by
  induction a with
  | zero =>
    have he := price_relabel hf.1 (wire Unit) (coordinates 0 X)
      (Fintype.equivOfCardEq (by simp)) (Fintype.equivOfCardEq (by simp))
      (Fintype.equivOfCardEq (by simp)) (by intros; simp [wire, delta, coordinates])
    have hw : f (wire Unit) = (Fintype.card Unit : ℝ) ^ (2 / 3 : ℝ) := hf.2.2 Unit
    simp [he, hw]
  | succ n ih =>
    have he := price_relabel hf.1 (grouped X (coordinates n X)) (coordinates (n+1) X)
      (Fin.consEquiv _).symm (Fin.consEquiv _).symm (Fin.consEquiv _).symm (by
        intro i j k
        rw [coordinates, Fin.prod_univ_succ]
        rfl)
    have hm : f (grouped X (coordinates n X)) = f X * f (coordinates n X) := hp _ _
    rw [he, hm, ih, pow_succ']

def rationalPower {r m : ℕ} (a : ℕ) (M : Matrix K I ℚ)
    (u : Fin r ≃ (Fin a → K)) (v : Fin m ≃ (Fin a → I)) :
    Matrix (Fin r) (Fin m) ℚ :=
  Matrix.of fun i j => ∏ z, M (u i z) (v j z)

theorem list_power {r m : ℕ} [DecidableEq I] (hf : LocalRules f) (hp : Multiplicative f)
    (a : ℕ) (M : Matrix K I ℚ) (u : Fin r ≃ (Fin a → K)) (v : Fin m ≃ (Fin a → I)) :
    value f (rationalPower a M u v) = f (listTensor (M.map (Rat.castHom ℂ))) ^ a := by
  rw [← power_value hf hp]
  refine price_relabel hf.1 _ _ v v u ?_
  intro x y z
  by_cases h : x = y
  · subst y
    simp [columns, extend, rationalPower, coordinates, listTensor]
  have hn : ∃ w, v x w ≠ v y w := by
    by_contra! he
    exact h (v.injective (funext he))
  obtain ⟨w, hw⟩ := hn
  rw [columns, ite_eq_right h, coordinates]
  exact (Finset.prod_eq_zero (Finset.mem_univ w) (by simp [listTensor, hw])).symm

theorem power_direction (k a : ℕ) :
    ∃ V : Matrix (Fin (2 ^ (k * a))) (Fin (2 ^ ((k+1) * a))) ℚ,
      ∀ f : Evaluation, LocalRules f → Multiplicative f →
      0 < value f V ∧ bits (value f V) = a * bits (f (listTensor (twoBases ℂ k))) := by
  let u : Fin (2 ^ (k * a)) ≃ (Fin a → Word k) :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_fun, card_word, Fintype.card_fin, pow_mul])).symm
  let v : Fin (2 ^ ((k+1) * a)) ≃ (Fin a → (Word k ⊕ Word k)) :=
    (Fintype.equivFinOfCardEq (by
      rw [Fintype.card_fun, Fintype.card_sum, card_word, Fintype.card_fin, pow_mul, pow_succ,
        mul_two])).symm
  refine ⟨rationalPower a (twoBases ℚ k) u v, ?_⟩
  intro f hf hp
  have he : value f (rationalPower a (twoBases ℚ k) u v) =
      f (listTensor ((twoBases ℚ k).map (Rat.castHom ℂ))) ^ a := list_power hf hp a _ _ _
  rw [he, twoBases_cast]
  refine ⟨pow_pos (twoBases_positive hf.1 hf.2.2 k) a, ?_⟩
  rw [bits, Real.logb_pow, bits]
  ring

theorem power_sizes (k a : ℕ) :
    0 < 2 ^ (k * a) ∧ (2 : ℕ) ^ (k * a) ≤ 2 ^ ((k + 1) * a) ∧
    baseline (2 ^ (k * a)) (2 ^ ((k + 1) * a)) = a * (3 / 2 * (k : ℝ) + 1) ∧
    degree (2 ^ (k * a)) (2 ^ ((k + 1) * a)) = 1 + ⌈((a : ℝ) + 4) / 3⌉₊ := by
  refine ⟨by positivity, Nat.pow_le_pow_right (by decide) (by rw [add_mul]; omega), ?_, ?_⟩
  · unfold baseline
    push_cast
    simp only [Real.logb_pow, Real.logb_self_eq_one (by norm_num : 1 < (2 : ℝ))]
    push_cast
    ring
  · unfold degree
    push_cast
    rw [Real.logb_div (by positivity) (by positivity), Real.logb_pow, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num)]
    push_cast
    ring_nf

end ATG.A
