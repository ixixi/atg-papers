module

public import ATG.Graphs.Coloring

/-! A label read by two sites can be copied to the third at the cost
of its largest candidate list. The second reader controls the choice
of round and can read the third site's coordinate on the support. -/

@[expose] public section
noncomputable section
namespace ATG.Graphs

open ATG.A Finset
open scoped Classical

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  {f : Evaluation} {q R n : ℕ} {b : ℝ}

/-- Use the first successful round at each coordinate of the second site. -/
theorem copy_rounds (hb : b < 1) (hf : Weighted b f) (hR : 0 < R)
    (hn : Fintype.card J < 2^n)
    (X : Triple I J K) (h : I → Fin q) (l : J → Fin q) (r : J → K)
    (s : K → Finset (Fin q)) (hs : ∀ k, (s k).card ≤ R)
    (hl : ∀ i j k, X i j k ≠ 0 → h i = l j ∧ r j = k ∧ l j ∈ s k) :
    f (appendLabel X h) ≤ n * (f X * (↑(2*R) : ℝ)^b) := by
  obtain ⟨c,t,ht,_⟩ := separating_rounds hR hn l (s ∘ r) (fun j => hs _)
  let T (a : Fin n) : Triple I J K := fun i j k => if t j = a then X i j k else 0
  have ht' (a : Fin n) : f (T a) ≤ f X := by
    let A := fun j y => if t j = a then delta j y else 0
    have he : T a = localImage delta A delta X := by
      funext i j k
      by_cases h : t j = a <;> simp [T,localImage,delta,A,ite_mul,h]
    rw [he]
    exact hf.1 _ _ _ _
  have hc (a : Fin n) :
      f (appendLabel (T a) (c a ∘ h)) ≤ f X * (↑(2*R) : ℝ)^b := by
    apply (copy_label hb hf (by positivity) _ _ (c a ∘ l) ?_).trans
    · exact mul_le_mul_of_nonneg_right (ht' a) (by positivity)
    intro i j k hx
    have hne : X i j k ≠ 0 := by intro hz; simp [T,hz] at hx
    exact congrArg (c a) (hl _ _ _ hne).1
  let Y (a : Fin n) := appendLabel (T a) h
  have hy (a : Fin n) : f (Y a) ≤ f X * (↑(2*R) : ℝ)^b := by
    let D := fun k : K × Fin q => fun z : K × Fin (2*R) =>
      if k.2 ∈ s k.1 then delta (k.1,c a k.2) z else 0
    have he : Y a = localImage delta delta D (appendLabel (T a) (c a ∘ h)) := by
      funext i j ⟨k,w⟩
      by_cases hw : w ∈ s k
      · simp only [localImage, D, delta, hw, ite_true, ite_mul, one_mul, zero_mul, Fintype.sum_ite_eq]
        by_cases hn : T a i j k = 0
        · simp [Y,appendLabel,hn]
        have he : t j = a := by by_contra ht; simp [T,ht] at hn
        have hx : X i j k ≠ 0 := by intro hz; simp [T,hz] at hn
        obtain ⟨hi,hr,_⟩ := hl i j k hx
        have heq : c a w = c a (h i) ↔ w = h i := by
          rw [hi,← he]
          exact ⟨ht j w (by simpa [hr] using hw),congrArg _⟩
        simp only [Y,appendLabel,Function.comp_apply,heq]
      have hz : w = h i → X i j k = 0 := by
        intro hi
        by_contra hn
        obtain ⟨he,_,hm⟩ := hl i j k hn
        exact hw ((hi.trans he).symm ▸ hm)
      by_cases hi : w = h i
      · simp [Y,appendLabel,T,hz hi,localImage,D,hw]
      simp [Y,appendLabel,hi,localImage,D,hw]
    rw [he]
    exact (hf.1 _ _ _ _).trans (hc a)
  have hsum : appendLabel X h = ∑ a, Y a := by
    funext i j k
    by_cases he : k.2 = h i <;> simp [Y,appendLabel,T,he]
  rw [hsum]
  apply (weighted_sum hb hf _ _).trans
  calc
    _ ≤ ∑ _a : Fin n, f X * (↑(2*R) : ℝ)^b := sum_le_sum (fun a _ => hy a)
    _ = _ := by simp

/-- Tensor powers remove both the factor two in the number of colours
and the ordinary sum over rounds. The original tensor and lists are fixed. -/
theorem copy_from_list (hb : b < 1) (hf : Weighted b f) (hR : 0 < R)
    (X : Triple I J K) (h : I → Fin q) (l : J → Fin q) (r : J → K)
    (s : K → Finset (Fin q)) (hs : ∀ k, (s k).card ≤ R)
    (hl : ∀ i j k, X i j k ≠ 0 → h i = l j ∧ r j = k ∧ l j ∈ s k) :
    f (appendLabel X h) ≤ f X * (R : ℝ)^b := by
  apply subexponential (c := Fintype.card J * (2:ℝ)^b) (d := 0)
    (mul_nonneg (weighted_nonneg hb hf _) (by positivity))
  intro n hn
  let d := Fintype.card J
  let e : (Fin n → Fin q) ≃ Fin (q^n) := Fintype.equivFinOfCardEq (by simp)
  let u := fun i : Fin n → I => e (h ∘ i)
  let v := fun j : Fin n → J => e (l ∘ j)
  let S := fun k : Fin n → K => (Fintype.piFinset (s ∘ k)).image e
  have hs' (k) : (S k).card ≤ R^n := by
    apply card_image_le.trans
    rw [Fintype.card_piFinset]
    calc
      _ ≤ ∏ _ : Fin n, R := prod_le_prod (fun i _ => hs _)
      _ = _ := by simp
  have hl' (i j k) (hx : coordinates n X i j k ≠ 0) :
      u i = v j ∧ r ∘ j = k ∧ v j ∈ S k := by
    have h' (a : Fin n) := hl (i a) (j a) (k a) (prod_ne_zero_iff.mp hx a (mem_univ a))
    exact ⟨congrArg e (funext fun a => (h' a).1), funext fun a => (h' a).2.1,
      mem_image.mpr ⟨_,Fintype.mem_piFinset.mpr (fun a => (h' a).2.2),rfl⟩⟩
  have hn' : Fintype.card (Fin n → J) < 2^(d*n) := by
    rw [Fintype.card_pi_const, pow_mul]
    exact Nat.pow_lt_pow_left Nat.lt_two_pow_self hn.ne'
  have hh := copy_rounds hb hf (pow_pos hR n) hn' (coordinates n X) u v
    (fun j => r ∘ j) S hs' hl'
  unfold u d at hh
  rw [copy_power hf n e, weighted_power hf] at hh
  push_cast at hh
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast_mul (by positivity),
    mul_comm (n:ℝ) b, Real.rpow_mul_natCast (by positivity)] at hh
  rw [mul_pow]
  convert hh using 1
  ring

end ATG.Graphs
