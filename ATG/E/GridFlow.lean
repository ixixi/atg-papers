module

public import ATG.E.IntegralFlow
public import ATG.E.GridFamily
public import ATG.E.SmallBatch

/-! The exact flow test on the four-dimensional grid. -/

@[expose] public section

namespace ATG.Projective
open Finset

theorem gathered_total {X I : Type} [Fintype I] [Fintype X] [DecidableEq X]
    {A : I → Type} [∀ i, Fintype (A i)] (E : ∀ i, A i → X) (f : ∀ i, Stock (A i)) :
    (∑ x, gathered E f x) = ∑ i, ∑ a, f i a := by
  simp only [gathered,Finset.sum_apply,scatter]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => by rw [sum_comm]; simp

theorem LineFlow.total {X I : Type} [Fintype I] [Fintype X] [DecidableEq X]
    {A : I → Type} [∀ i, Fintype (A i)] {E : ∀ i, A i → X} {s t : Stock X}
    {L : Stock I} {f : ∀ i, Stock (A i)} (h : LineFlow E s t L f) :
    (∑ x, t x) + (∑ i, L i) = ∑ x, s x := by
  have he := congrArg (fun u : Stock X => ∑ x, u x) h.2.2
  simp only [Pi.add_apply,sum_add_distrib,gathered_total,h.2.1,Spread,sum_const,card_univ,
    smul_eq_mul,add_mul,one_mul] at he
  omega

def entry4 (f : Fin 4 → Triple → Letter → ℕ) (w : Quad) :=
  ∑ j : Fin 4, f j (rotate4 j w).2 (rotate4 j w).1

theorem gathered_grid (f : Fin 4 → Triple → Letter → ℕ) (w : Quad) :
    gathered gridPlace (Function.uncurry f) w = entry4 f w := by
  simp [gathered,Finset.sum_apply,Fintype.sum_prod_type,grid_scatter,extend4,entry4]

def readFlow (r : Fin 4 → Letter → Letter → Letter → ℕ) (j : Fin 4) (t : Triple) (a : Letter) :=
  (r j t.1 t.2.1 t.2.2 / 10^a.val) % 10

def gridCheck (L : Fin 4 → Triple → ℕ) (f : Fin 4 → Triple → Letter → ℕ) (q : ℕ) : Prop :=
  (∀ j a b c, (∀ x, f j (a,b,c) x ≤ 2 * L j (a,b,c)) ∧
    (∑ x, f j (a,b,c) x) = 7 * L j (a,b,c)) ∧
  ∀ a b c e, let w : Quad := (a,b,c,e)
             goal4 q w + entry4 f w = launch q w + entry4 (fun j t _ => L j t) w

instance gridCheckDec (L : Fin 4 → Triple → ℕ) (f : Fin 4 → Triple → Letter → ℕ) (q : ℕ) :
    Decidable (gridCheck L f q) := by unfold gridCheck; infer_instance

variable {L : Fin 4 → Triple → ℕ} {f : Fin 4 → Triple → Letter → ℕ} {q : ℕ}

theorem gridCheck.flow (h : gridCheck L f q) :
    LineFlow gridPlace (launch q) (goal4 q) (Function.uncurry L) (Function.uncurry f) := by
  refine ⟨?_,?_,?_⟩
  · rintro ⟨j,a,b,c⟩; exact (h.1 j a b c).1
  · rintro ⟨j,a,b,c⟩
    simpa [gridPlace,Letter] using (h.1 j a b c).2
  · funext ⟨a,b,c,e⟩
    rw [Pi.add_apply,Pi.add_apply,gathered_grid,
      show (Spread (Function.uncurry L) : Fin 4 × Triple → Stock Letter) =
        Function.uncurry (fun j t _ => L j t) by rfl,gathered_grid]
    exact h.2 a b c e

theorem gridFlow_iff {K F : Type*} [Field K] [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {D : Letter → Plane K} (hd : Six D) (s t : Stock Quad) :
    (∃ (l : Stock (Fin 4 × Triple)) (u : Fin 4 × Triple → Letter → F),
      Filled gridPlace s t l u) ↔ ∃ n, Depth D n s t := by
  have hc : ∀ x : Quad, ∃ i a, gridPlace i a = x := by
    rintro ⟨a,b,c,e⟩
    exact ⟨(0,(b,c,e)),a,by simp [gridPlace, place4,rotate4]⟩
  simp_rw [filled_iff F (grid_distinct hd) hc,grid_iff]

theorem grid_totals (q : ℕ) :
    (∑ w, launch q w) = 512*q ∧ (∑ w, goal4 q w) = 256*q := by
  have he (s : Quad → ℕ) : (∑ w, s w) = volume4 s := by
    simp [volume4,Fintype.sum_prod_type]
  have ha : volume4 (launch 1) = 512 ∧ volume4 (goal4 1) = 256 := by decide +kernel
  rw [← he, ← he] at ha
  simp only [launch, goal4, one_mul] at ha
  simp only [launch,goal4,← Finset.mul_sum,ha.1,ha.2,mul_comm,true_and]

theorem gridCheck.total (h : gridCheck L f q) :
    lineTotal L = 256*q ∧ (∑ j, ∑ t, ∑ a, f j t a) = 7*(256*q) := by
  have he := h.flow.total
  rw [(grid_totals q).1,(grid_totals q).2,Fintype.sum_prod_type] at he
  have hm : (∑ j, ∑ t, L j t) = 256*q := by simp only [Function.uncurry] at he; omega
  constructor
  · simpa only [lineTotal,Fintype.sum_prod_type] using hm
  · rw [← hm]
    simp only [Finset.mul_sum]
    exact sum_congr rfl fun j _ => sum_congr rfl fun t _ => (h.1 j t.1 t.2.1 t.2.2).2

end ATG.Projective
