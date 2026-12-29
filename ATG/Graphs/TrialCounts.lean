module

public import ATG.Graphs.Regular

/-! Exact one-round and multi-round counting statements for the two covering arguments. -/

@[expose] public section
noncomputable section
namespace ATG.Graphs

open ATG.Types Finset Equiv
open scoped Classical

variable {W J G : Type} [Fintype W] [Fintype J] [Group G] [Fintype G]

theorem pair_collision {R : ℕ} {v w : W} (h : v ≠ w) :
    Fintype.card {c : Paint W R // c v = c w} * (2*R) = Fintype.card (Paint W R) := by
  let e : {c : Paint W R // c v = c w} × Fin (2*R) ≃ Paint W R :=
    { toFun := fun p => Function.update p.1.val v p.2
      invFun := fun c => (⟨Function.update c v (c w), by simp [h.symm]⟩,c v)
      left_inv := by
        rintro ⟨⟨c,hc⟩,a⟩
        simp [Function.update_of_ne h.symm,← hc]
      right_inv := by
        intro c
        simp }
  simpa using Fintype.card_congr e

theorem missed_rounds {R n : ℕ} (hR : 0 < R)
    (l : J → W) (s : J → Finset W) (hs : ∀ j, (s j).card ≤ R) :
    2^n * Fintype.card {c : Fin n → Paint W R // ∃ j, ∀ i, ¬Isolates (s j) (l j) (c i)} ≤
      Fintype.card J * Fintype.card (Fin n → Paint W R) := by
  let U := {c : Fin n → Paint W R // ∃ j, ∀ i, ¬Isolates (s j) (l j) (c i)}
  let B (j : J) := {c : Paint W R // ¬Isolates (s j) (l j) c}
  let code : U → Σ j, Fin n → B j :=
    fun c => ⟨c.property.choose,fun i => ⟨c.val i,c.property.choose_spec i⟩⟩
  let read : (Σ j, Fin n → B j) → Fin n → Paint W R := fun p i => (p.2 i).val
  have hi : Function.Injective code := fun _ _ h => Subtype.ext (congrArg read h)
  have hcard := Fintype.card_le_of_injective code hi
  rw [Fintype.card_sigma] at hcard
  apply (Nat.mul_le_mul_left (2^n) hcard).trans
  rw [mul_sum]
  calc
    _ ≤ ∑ _j : J, Fintype.card (Fin n → Paint W R) := by
      apply sum_le_sum
      intro j _
      rw [Fintype.card_pi_const,← mul_pow,Fintype.card_pi_const]
      exact Nat.pow_le_pow_left (collision_bound hR _ (hs j) (l j)) _
    _ = _ := by simp

theorem missed_translates (s : Finset G) (g : G) (k : ℕ) :
    Fintype.card {t : Fin k → G // ∀ i, t i * g ∉ s} =
      (Fintype.card G - s.card)^k := by
  let e : {t : Fin k → G // ∀ i, t i * g ∉ s} ≃ (Fin k → ↥(sᶜ)) :=
    { toFun := fun t i => ⟨t.val i*g,mem_compl.mpr (t.property i)⟩
      invFun := fun u => ⟨fun i => (u i).val*g⁻¹,fun i => by
        simpa using (mem_compl.mp (u i).property)⟩
      left_inv := by intro t; ext i; simp
      right_inv := by intro u; ext i; simp }
  rw [Fintype.card_congr e,Fintype.card_pi_const,Fintype.card_coe,card_compl]

theorem missed_cover (s : Finset G) (k : ℕ) :
    Fintype.card {t : Fin k → G // ∃ g, ∀ i, t i * g ∉ s} ≤
      Fintype.card G * (Fintype.card G - s.card)^k := by
  let U := {t : Fin k → G // ∃ g, ∀ i, t i * g ∉ s}
  let code : U → Σ g, {t : Fin k → G // ∀ i, t i * g ∉ s} :=
    fun t => ⟨t.property.choose,t.val,t.property.choose_spec⟩
  have hi : Function.Injective code := fun _ _ h => Subtype.ext (congrArg (fun a => a.2.val) h)
  have hc := Fintype.card_le_of_injective code hi
  simpa only [Fintype.card_sigma,missed_translates,sum_const,card_univ,smul_eq_mul] using hc

end ATG.Graphs
