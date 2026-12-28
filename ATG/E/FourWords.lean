module

public import ATG.E.Eight
public import ATG.E.LineValue

/-! The two four-digit constructions in tensor coordinates. -/

@[expose] public section

namespace ATG.Projective
open Matrix Finset

def spell4 (f : Fin 4 → Letter) (x : Word 4 4) : Quad :=
  (f (x 0), f (x 1), f (x 2), f (x 3))

def quadEquiv : (Fin 4 × Fin 4 × Fin 4 × Fin 4) ≃ Word 4 4 where
  toFun p := ![p.1,p.2.1,p.2.2.1,p.2.2.2]
  invFun x := (x 0,x 1,x 2,x 3)
  left_inv _ := rfl
  right_inv x := by funext i; fin_cases i <;> rfl

theorem spell4_census (f : Fin 4 → Letter) (S : Letter → Bool)
    (h : ∀ a, occurs f a = if S a then 1 else 0) : census (spell4 f) = fourth S := by
  funext ⟨a,b,c,e⟩
  unfold census
  rw [← Equiv.sum_comp quadEquiv]
  simp only [Fintype.sum_prod_type]
  calc
    _ = occurs f e * (occurs f c * (occurs f b * occurs f a)) := by
      simp only [occurs, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
        Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun u _ => ?_
      change (if (f x,f y,f z,f u) = (a,b,c,e) then 1 else 0) = _
      by_cases ha : f x = a <;> by_cases hb : f y = b <;> by_cases hc : f z = c <;>
        by_cases he : f u = e <;> simp [ha,hb,hc,he]
    _ = _ := by
      rw [h,h,h,h]
      unfold fourth
      cases ha : S a <;> cases hb : S b <;> cases hc : S c <;> cases he : S e <;> rfl

theorem source4_census (q : ℕ) :
    census (fun p : Bool × Label q 4 4 => spell4 (srcLetter p.1) p.2.2) = launch q := by
  have ha : census (spell4 (srcLetter true)) = fourth firstSet := by
    apply spell4_census
    simp only [occurs, Fin.sum_univ_succ, Fin.sum_univ_zero]
    decide
  have hb : census (spell4 (srcLetter false)) = fourth secondSet := by
    apply spell4_census
    simp only [occurs, Fin.sum_univ_succ, Fin.sum_univ_zero]
    decide
  funext w
  unfold launch
  rw [← ha, ← hb]
  simp only [census, Fintype.sum_prod_type, Fintype.sum_bool]
  change (∑ _ : Fin q, census (spell4 (srcLetter true)) w) +
    (∑ _ : Fin q, census (spell4 (srcLetter false)) w) = _
  simp only [sum_const, card_univ,
    Fintype.card_fin, smul_eq_mul, mul_add]
  rfl

theorem target4_census (p : ℕ) :
    census (fun b : Label p 4 4 => spell4 tgtLetter b.2) = goal4 p := by
  have ha : census (spell4 tgtLetter) = fourth outputSet := by
    apply spell4_census
    simp only [occurs, Fin.sum_univ_succ, Fin.sum_univ_zero]
    decide
  funext w
  unfold goal4
  rw [← ha]
  simp only [census, Fintype.sum_prod_type]
  change (∑ _ : Fin p, census (spell4 tgtLetter) w) = _
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  rfl

variable {K : Type*} [Field K] {x y : Fin 4 → Plane K} {p q : ℕ}
noncomputable section

theorem direction4_grid (D : Letter → Plane K) (f : Fin 4 → Letter) (x : Word 4 4) :
    direction4 D (spell4 f x) = grid (fun _ => D ∘ f) x := by
  funext k
  simp [direction4, spell4, grid, tensor, Fin.prod_univ_succ, mul_assoc]

theorem align_letter (hx : Configuration x) (hy : Configuration y) (i : Bool) (a : Fin 4) :
    ∃ c : K, alphabet hx hy (srcLetter i a) = c • align hx hy i (x a) := by
  fin_cases a
  · cases i <;> exact align_zero hx hy _
  · cases i <;> exact align_one hx hy _
  · refine ⟨1,?_⟩
    rw [one_smul]
    cases i
    · exact (align_two hx hy false).symm
    · exact (align_two hx hy true).symm
  · refine ⟨1,?_⟩
    rw [one_smul]
    cases i <;> rfl

def ExactFour (hx : Configuration x) (hy : Configuration y) (q p : ℕ) : Prop :=
  ∃ A B : Bool → Matrix (Label p 4 4) (Label q 4 4) K,
    diagonal (copies p (fun _ : Fin 4 => y)) =
      ∑ i, image (copies q (fun _ => align hx hy i ∘ x)) (A i) (B i)

theorem four_from_routine (hx : Configuration x) (hy : Configuration y)
    (h : Routine (alphabet hx hy) (launch q) (goal4 p)) : ExactFour hx hy q p := by
  let D := alphabet hx hy
  have hm := h.realizes.on_labels (source4_census q) (target4_census p)
  have he : D ∘ tgtLetter = y := by funext a; fin_cases a <;> rfl
  have ht : Moves K (fun a : Bool × Label q 4 4 =>
      grid (fun _ => D ∘ srcLetter a.1) a.2.2)
      (copies p (fun _ : Fin 4 => y)) := by
    rw [← he]
    unfold copies
    simpa only [Function.comp_def, direction4_grid, D] using hm
  choose c hc using align_letter hx hy
  apply Moves.split (v := fun i => copies q (fun _ : Fin 4 => align hx hy i ∘ x))
  apply Moves.compose _ ht
  apply moves_relabel (Equiv.refl _) (fun a => ∏ j, c a.1 (a.2.2 j))
  intro a
  exact grid_scale _ (D ∘ srcLetter a.1) (c a.1) (hc a.1) a.2.2

theorem four_exact (hx : Configuration x) (hy : Configuration y) (hne : ¬ Equivalent x y) :
    ExactFour hx hy 8 8 := four_from_routine hx hy (eightRoutine (alphabet_six hx hy hne))

theorem four_gain (hx : Configuration x) (hy : Configuration y) (hne : ¬ Equivalent x y) :
    ExactFour hx hy 34320 34608 := four_from_routine hx hy (gainRoutine (alphabet_six hx hy hne))

theorem four_numbers :
    Fintype.card (Word 4 4) = 256 ∧ Fintype.card (Label 8 4 4) = 2048 ∧
    Fintype.card (Bool × Label 8 4 4) = 4096 ∧
    (∀ k : Fin 5, 288 ≤ budget 4 4 k.val + budget 4 4 (4-k.val)) ∧
    budget 4 4 2 = 144 ∧ 144 + 144 = 288 ∧ 256 < 288 := by
  simp only [Label, Word, Fintype.card_prod, Fintype.card_bool, Fintype.card_fun,
    Fintype.card_fin]
  decide

variable {U W : Type*} [Fintype U] [Fintype W]

theorem ExactFour.probe (hx : Configuration x) (hy : Configuration y)
    (h : ExactFour hx hy q p) (M : Space K 4 →ₗ[K] Matrix U W K) :
    p * (∑ w, (M (grid (fun _ : Fin 4 => y) w)).rank) ≤
      q * (∑ i, ∑ w, (M (grid (fun _ : Fin 4 => align hx hy i ∘ x) w)).rank) := by
  obtain ⟨A,B,he⟩ := h
  have hv := exact_test_bound M _ _ A B he
  simp only [copies, Fintype.sum_prod_type, sum_const, card_univ, Fintype.card_fin,
    smul_eq_mul, ← mul_sum] at hv
  exact hv

theorem four_probe_eight (hx : Configuration x) (hy : Configuration y)
    (hne : ¬ Equivalent x y) (M : Space K 4 →ₗ[K] Matrix U W K) :
    (∑ w, (M (grid (fun _ : Fin 4 => y) w)).rank) ≤
      (∑ i, ∑ w, (M (grid (fun _ : Fin 4 => align hx hy i ∘ x) w)).rank) := by
  have hv := ExactFour.probe hx hy (four_exact hx hy hne) M
  omega

theorem four_probe_bound (hx : Configuration x) (hy : Configuration y)
    (hne : ¬ Equivalent x y) (M : Space K 4 →ₗ[K] Matrix U W K) :
    721 * (∑ w, (M (grid (fun _ : Fin 4 => y) w)).rank) ≤
      715 * (∑ i, ∑ w, (M (grid (fun _ : Fin 4 => align hx hy i ∘ x) w)).rank) := by
  have hv := ExactFour.probe hx hy (four_gain hx hy hne) M
  omega

end
end ATG.Projective
