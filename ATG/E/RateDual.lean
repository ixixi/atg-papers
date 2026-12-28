module

public import ATG.E.LineFamily

/-! Finite-depth rational attainment and duality, including depth zero. -/

@[expose] public section

namespace ATG.Projective
open Finset
noncomputable section

variable {K F : Type*} [Field K] [Field F] [LinearOrder F] [IsStrictOrderedRing F]
variable {X I : Type} [DecidableEq X] {A : I → Type} [∀ i, Fintype (A i)]
  [∀ i, DecidableEq (A i)]
variable {D : ∀ i, A i → Plane K} {E : ∀ i, A i → X} {h : ℕ}

def Prices (E : ∀ i, A i → X) (W : Fin (h+1) → X → F) : Prop :=
  (∀ j, 0 ≤ W j) ∧ ∀ i : Fin h, Adjacent E (W i.castSucc) (W i.succ)

variable [Fintype X]

omit [DecidableEq X] [LinearOrder F] [IsStrictOrderedRing F] in
theorem mass_multiple (U : X → F) (s : Stock X) (q : ℕ) :
    mass U (q • s) = q * mass U s := by
  simp only [mass,Pi.smul_apply,smul_eq_mul,Nat.cast_mul,mul_sum,mul_left_comm]

theorem price_drop (hd : Directions D) {s t} (e : Exec (Simultaneous E D) h s t)
    {W : Fin (h+1) → X → F} (hw : Prices E W) : mass (W (Fin.last h)) t ≤ mass (W 0) s := by
  induction e with
  | zero a => exact mass_mono (hw.1 _) le_rfl a
  | @step s t u h a b ih =>
    have hp : Prices E (fun j : Fin (h+1) => W j.castSucc) :=
      ⟨fun _ => hw.1 _,fun i => hw.2 i.castSucc⟩
    exact (stage_mono hd (hw.1 _) (hw.2 (Fin.last h)) b).trans (ih hp)

theorem price_upper (hd : Directions D) {s t : Stock X} {q p : ℕ}
    (e : Exec (Simultaneous E D) h (q • s) (p • t))
    {W : Fin (h+1) → X → F} (hw : Prices E W) :
    p * mass (W (Fin.last h)) t ≤ q * mass (W 0) s := by
  simpa only [mass_multiple] using price_drop hd e hw

variable [Fintype I]

theorem rate_dual (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (hd : Directions D) (E : ∀ i, A i → X) (h : ℕ) (s t : Stock X) (ht : t ≠ 0) :
    ∃ (W : Fin (h+1) → Stock X) (q p : ℕ), 0 < q ∧
      Exec (Simultaneous E D) h (q • s) (p • t) ∧
      Prices E (fun j x => (W j x : R)) ∧ 0 < W (Fin.last h) ⬝ᵥ t ∧
      p * (W (Fin.last h) ⬝ᵥ t) = q * (W 0 ⬝ᵥ s) ∧
      ∀ a b : ℕ, Exec (Simultaneous E D) h (a • s) (b • t) → b*q ≤ a*p := by
  obtain ⟨W,q,p,hW,hT,hq,hp,hr⟩ := timed_balance (parallel_lines E D)
    (finiteMoves E) (move_runs hd E) (moves_mass hd E) h s t ht
  have hw : Prices E (fun j x => (W j x : ℚ)) :=
    ⟨fun _ _ => Nat.cast_nonneg _,fun i => prices_adjacent ℚ (hW i)⟩
  refine ⟨W,q,p,hq,hr,
    ⟨fun _ _ => Nat.cast_nonneg _,fun i => prices_adjacent R (hW i)⟩,hT,hp,fun a b he => ?_⟩
  have hy := price_upper hd he hw
  rw [mass_cast,mass_cast] at hy
  have hb : b * (W (Fin.last h) ⬝ᵥ t) ≤ a * (W 0 ⬝ᵥ s) := by exact_mod_cast hy
  apply Nat.le_of_mul_le_mul_right _ hT
  rw [mul_assoc a p,hp]
  convert Nat.mul_le_mul_left q hb using 1 <;> ring

end
end ATG.Projective
