module

public import ATG.E.IntegralMatching

/-! With integral losses, real feasibility already gives a schedule with
the prescribed multiplicities. -/

@[expose] public section

namespace ATG.Projective
open Finset
noncomputable section

variable {I X : Type} [Fintype I] [Fintype X] [DecidableEq X]
    {A : I → Type} [∀ i, Fintype (A i)] {E : ∀ i, A i → X}
    {s t : Stock X} {L : Stock I}
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

def Filled (E : ∀ i, A i → X) (s t : Stock X) (L : Stock I) (f : ∀ i, A i → F) : Prop :=
  (∀ i a, 0 ≤ f i a ∧ f i a ≤ 2 * L i) ∧
  (∀ i, (∑ a, f i a) = (↑(Fintype.card (A i))+1)*L i) ∧
  ∀ x, (t x : F) + (∑ i, ∑ a, if E i a = x then f i a else 0) =
    s x + (gathered E (Spread L) x : F)

variable {f : ∀ i, A i → F}

omit [Fintype X] in
theorem LineFlow.filled (F : Type*) [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {g : ∀ i, Stock (A i)} (h : LineFlow E s t L g) :
    Filled E s t L (fun i a => (g i a : F)) := by
  refine ⟨fun i a => ⟨Nat.cast_nonneg _,by dsimp only; exact_mod_cast h.1 i a⟩,fun i => ?_,fun x => ?_⟩
  · dsimp only; exact_mod_cast h.2.1 i
  · have hh := congrFun h.2.2 x
    simp only [Pi.add_apply,gathered,Finset.sum_apply,scatter] at hh
    simp only [gathered,Finset.sum_apply,scatter,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero]
    exact_mod_cast hh

theorem Filled.integral [∀ i, Nonempty (A i)] (h : Filled E s t L f) :
    ∃ g, LineFlow E s t L g := by
  classical
  let c := fun e : Sigma A => 2 * L e.1
  let b := fun i => (Fintype.card (A i)-1) * L i
  let r := fun x => s x + gathered E (Spread L) x - t x
  let R := fun (e : Sigma A) (v : I ⊕ X) =>
    v = Sum.inl e.1 ∨ v = Sum.inr (E e.1 e.2)
  let u := fun e : Sigma A => f e.1 e.2
  let B := fun e : Sigma A => (c e : F) - u e
  let W := fun e : Sigma A => Sum.elim (fun i => if e.1 = i then B e else 0)
    (fun x => if E e.1 e.2 = x then u e else 0)
  have hc (e) : 0 ≤ B e := sub_nonneg.mpr (by simpa [c,u] using (h.1 e.1 e.2).2)
  have hn : ∀ e v, 0 ≤ W e v := by
    rintro e (i|x) <;> simp only [W,Sum.elim_inl,Sum.elim_inr] <;> split
    · exact hc e
    · exact le_rfl
    · exact (h.1 e.1 e.2).1
    · exact le_rfl
  have hr : ∀ e v, ¬ R e v → W e v = 0 := by
    rintro e (i|x) he <;> simp only [R,Sum.inl.injEq,Sum.inr.injEq,not_or] at he <;>
      simp [W,Ne.symm he.1,Ne.symm he.2]
  have hs : ∀ e, (∑ v, W e v) = ↑(c e) := by
    intro e
    simp [Fintype.sum_sum_type,W,B]
  have hi (i) : b i + (Fintype.card (A i)+1)*L i = Fintype.card (A i)*(2*L i) := by
    rw [show b i = _ from rfl,← add_mul (Fintype.card (A i)-1),← mul_assoc]
    have hpos : 0 < Fintype.card (A i) := Fintype.card_pos
    congr 1; omega
  have hx (x) : t x + r x = s x + gathered E (Spread L) x := by
    apply Nat.add_sub_of_le
    apply Nat.cast_le (α := F) |>.mp
    rw [Nat.cast_add,← h.2.2]
    exact le_add_of_nonneg_right (sum_nonneg fun i _ => sum_nonneg fun a _ => by
      split; exact (h.1 i a).1; exact le_rfl)
  have ht : ∀ v, (∑ e, W e v) = ↑(Sum.elim b r v) := by
    rintro (i|x)
    · rw [Fintype.sum_sigma,Fintype.sum_eq_single i]
      · simp only [W,B,c,u,Sum.elim_inl,ite_true,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,h.2.1]
        apply sub_eq_iff_eq_add.mpr
        exact_mod_cast (hi i).symm
      · intro j hj; simp [W,hj]
    · simp only [Fintype.sum_sigma,W,u,Sum.elim_inr]
      apply add_left_cancel (a := (t x : F))
      rw [h.2.2]
      exact_mod_cast (hx x).symm
  obtain ⟨g,hg,hg₁,hg₂⟩ := integral_allocation c _ R W hn hr hs ht
  let k := fun i a => g ⟨i,a⟩ (Sum.inr (E i a))
  let z := fun i a => g ⟨i,a⟩ (Sum.inl i)
  have hl (i a j) : g ⟨i,a⟩ (Sum.inl j) = if i = j then z i a else 0 := by
    split
    · next h => subst j; rfl
    · next h => exact hg _ _ (by simp [R,Ne.symm h])
  have hw (i a x) : g ⟨i,a⟩ (Sum.inr x) = if E i a = x then k i a else 0 := by
    split
    · next h => subst x; rfl
    · next h => exact hg _ _ (by simp [R,Ne.symm h])
  have hk (i a) : z i a + k i a = 2 * L i := by
    have he := hg₁ ⟨i,a⟩
    simpa [Fintype.sum_sum_type,hl,hw,c] using he
  refine ⟨k,fun i a => (Nat.le_add_left _ _).trans_eq (hk i a),fun i => ?_,?_⟩
  · have he : (∑ a, z i a) = b i := by
      have hh := hg₂ (Sum.inl i)
      rw [Fintype.sum_sigma,Fintype.sum_eq_single i] at hh
      · simpa [hl] using hh
      · intro j hj; simp [hl,hj]
    have hh := sum_congr (s₁ := univ) rfl fun a _ => hk i a
    rw [sum_add_distrib,he,sum_const,card_univ,smul_eq_mul,← hi] at hh
    exact Nat.add_left_cancel hh
  · funext x
    have he : gathered E k x = r x := by
      simpa only [Fintype.sum_sigma,hw,gathered,Finset.sum_apply,scatter,Sum.elim_inr] using hg₂ (Sum.inr x)
    rw [Pi.add_apply,he]
    exact hx x

variable {K : Type*} [Field K] {D : ∀ i, A i → Plane K}

theorem filled_iff (F : Type*) [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    [∀ i, Nonempty (A i)] [∀ i, DecidableEq (A i)] (hd : Directions D)
    (hc : ∀ x, ∃ i a, E i a = x) :
    (∃ (L : Stock I) (f : ∀ i, A i → F), Filled E s t L f) ↔
    ∃ n, Exec (Simultaneous E D) n s t := by
  rw [← flow_iff hd hc]
  exact ⟨fun ⟨L,_,h⟩ => ⟨L,h.integral⟩,fun ⟨L,_,h⟩ => ⟨L,_,h.filled F⟩⟩

end
end ATG.Projective
