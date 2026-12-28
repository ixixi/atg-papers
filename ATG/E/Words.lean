module

public import ATG.E.Certificate

/-! Binding the finite certificate to the tensor coordinates. -/

@[expose] public section

namespace ATG.Projective
open Finset Matrix

def srcLetter (i : Bool) : Fin 4 → Letter :=
  if i then ![0,1,2,4] else ![0,1,3,5]

def tgtLetter : Fin 4 → Letter := ![0,1,2,3]

def spelling (f : Fin 4 → Letter) (x : Word 3 4) : Triple :=
  (f (x 0), f (x 1), f (x 2))

def tripleEquiv : (Fin 4 × Fin 4 × Fin 4) ≃ Word 3 4 where
  toFun p := ![p.1,p.2.1,p.2.2]
  invFun x := (x 0,x 1,x 2)
  left_inv _ := rfl
  right_inv x := by funext i; fin_cases i <;> rfl

def occurs (f : Fin 4 → Letter) (a : Letter) : ℕ :=
  ∑ i, if f i = a then 1 else 0

theorem spelling_census (f : Fin 4 → Letter) (S : Letter → Bool)
    (h : ∀ a, occurs f a = if S a then 1 else 0) : census (spelling f) = cube S := by
  funext ⟨a,b,c⟩
  unfold census
  rw [← Equiv.sum_comp tripleEquiv]
  simp only [Fintype.sum_prod_type]
  calc
    _ = occurs f c * (occurs f b * occurs f a) := by
      simp only [occurs, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
        Finset.sum_congr rfl fun z _ => ?_
      change (if (f x,f y,f z) = (a,b,c) then 1 else 0) = _
      by_cases ha : f x = a <;> by_cases hb : f y = b <;> by_cases hc : f z = c <;>
        simp [ha,hb,hc]
    _ = _ := by
      rw [h,h,h]
      unfold cube
      cases ha : S a <;> cases hb : S b <;> cases hc : S c <;> rfl

theorem source_census :
    census (fun p : Bool × Word 3 4 => spelling (srcLetter p.1) p.2) = start := by
  have ha : census (spelling (srcLetter true)) = cube firstSet := by
    apply spelling_census
    simp only [occurs, Fin.sum_univ_succ, Fin.sum_univ_zero]
    decide
  have hb : census (spelling (srcLetter false)) = cube secondSet := by
    apply spelling_census
    simp only [occurs, Fin.sum_univ_succ, Fin.sum_univ_zero]
    decide
  rw [start, ← ha, ← hb]
  funext w
  simp only [census, Fintype.sum_prod_type, Fintype.sum_bool, Pi.add_apply]

theorem target_census : census (spelling tgtLetter) = finish := by
  apply spelling_census
  simp only [occurs, Fin.sum_univ_succ, Fin.sum_univ_zero]
  decide

variable {K : Type*} [Field K]

theorem direction_grid (d : Letter → Plane K) (f : Fin 4 → Letter) (x : Word 3 4) :
    direction d (spelling f x) = grid (fun _ => d ∘ f) x := by
  funext k
  simp [direction, spelling, grid, tensor, Fin.prod_univ_succ, mul_assoc]

theorem six_moves {d : Letter → Plane K} (hd : Six d) :
    Moves K (fun p : Bool × Word 3 4 => grid (fun _ => d ∘ srcLetter p.1) p.2)
      (grid (fun _ => d ∘ tgtLetter)) := by
  have h := (three_stages hd).on_labels source_census target_census
  simpa only [Function.comp_def, direction_grid] using h

theorem grid_scale {m n : ℕ} (x y : Fin m → Plane K) (c : Fin m → K)
    (h : ∀ a, y a = c a • x a) (w : Word n m) :
    grid (fun _ => y) w = (∏ j, c (w j)) • grid (fun _ => x) w := by
  funext k
  simp [grid, tensor, h, prod_mul_distrib]

theorem six_exact {d : Letter → Plane K} (hd : Six d) (x y : Fin 4 → Plane K)
    (g : Bool → Plane K ≃ₗ[K] Plane K) (h : ∀ i a, ∃ c : K, d (srcLetter i a) = c • g i (x a))
    (hy : ∀ a, d (tgtLetter a) = y a) :
    ∃ A B : Bool → Matrix (Word 3 4) (Word 3 4) K,
      diagonal (grid (fun _ : Fin 3 => y)) =
        ∑ i, image (grid (fun _ => g i ∘ x)) (A i) (B i) := by
  choose c hc using h
  have he : d ∘ tgtLetter = y := funext hy
  have hm := six_moves hd
  rw [he] at hm
  apply Moves.split (v := fun i => grid (fun _ => g i ∘ x))
  apply Moves.compose _ hm
  apply moves_relabel (Equiv.refl _) (fun p => ∏ j, c p.1 (p.2 j))
  intro p
  exact grid_scale (g p.1 ∘ x) (d ∘ srcLetter p.1) (c p.1) (hc p.1) p.2

end ATG.Projective
