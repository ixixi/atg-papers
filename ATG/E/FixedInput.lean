module

public import ATG.E.StaticBalance

/-! Translation of the largest output at fixed input by any attaining pair. -/

@[expose] public section

namespace ATG.Projective
open Finset
noncomputable section

def RepeatsAt (R : ℕ → ℕ → Prop) (B A : ℕ) : Prop :=
  ∃ (m : ℕ → ℕ) (N : ℕ), (∀ q, IsGreatest {p | R q p} (m q)) ∧
    (∀ q, m q + A ≤ m (q+B)) ∧ ∀ q, N ≤ q → m (q+B) = m q + A

theorem stops_falling {B : ℕ} (hB : 0 < B) (d : ℕ → ℕ) (hd : ∀ q, d (q+B) ≤ d q) :
    ∃ N, ∀ q, N ≤ q → d (q+B) = d q := by
  classical
  have hm (r : Fin B) : ∃ n, ∀ k, d (r.val+B*n) ≤ d (r.val+B*k) := by
    have he : ∃ z, ∃ k : ℕ, d (r.val+B*k) = z := ⟨_,0,rfl⟩
    obtain ⟨n,hn⟩ := Nat.find_spec he
    exact ⟨n,fun k => hn.le.trans (Nat.find_min' he ⟨k,rfl⟩)⟩
  choose n hn using hm
  refine ⟨B*(∑ r, n r),fun q hq => ?_⟩
  let r : Fin B := ⟨q%B,Nat.mod_lt _ hB⟩
  have hl : n r ≤ q/B := by
    apply (Nat.le_div_iff_mul_le hB).mpr
    rw [mul_comm]
    exact (Nat.mul_le_mul_left B (single_le_sum (f := n) (fun _ _ => Nat.zero_le _) (mem_univ r))).trans hq
  have he : r.val+B*(q/B) = q := Nat.mod_add_div _ _
  have hp : ∀ k, n r ≤ k → d (r.val+B*k) ≤ d (r.val+B*n r) := by
    intro k hk
    induction hk with
    | refl => exact le_rfl
    | step _ ih =>
      rw [Nat.mul_succ,← add_assoc]
      exact (hd _).trans ih
  apply le_antisymm (hd q)
  have hs := (hp _ hl).trans (hn r (q/B+1))
  rwa [Nat.mul_succ,← add_assoc,he] at hs

theorem translation {R : ℕ → ℕ → Prop} {B A : ℕ}
    (hB : 0 < B) (hz : ∀ q, R q 0)
    (ha : ∀ q p, R q p → R (q+B) (p+A)) (hu : ∀ q p, R q p → p*B ≤ q*A) :
    RepeatsAt R B A := by
  classical
  let m := fun q => Nat.findGreatest (R q) (q*A)
  have hm (q) : IsGreatest {p | R q p} (m q) :=
    ⟨Nat.findGreatest_spec (Nat.zero_le _) (hz q),fun p hp =>
      Nat.le_findGreatest ((Nat.le_mul_of_pos_right p hB).trans (hu _ _ hp)) hp⟩
  have hs (q) : m q+A ≤ m (q+B) := (hm _).2 (ha _ _ (hm q).1)
  let d := fun q => q*A - m q*B
  have hd (q) : d (q+B) ≤ d q := by
    have he := Nat.mul_le_mul_right B (hs q)
    rw [add_mul,mul_comm A B] at he
    simp only [d,add_mul]; omega
  obtain ⟨N,hN⟩ := stops_falling hB d hd
  refine ⟨m,N,hm,hs,fun q hq => ?_⟩
  have he := hN q hq
  have ha := hu q _ (hm q).1
  have hb := hu (q+B) _ (hm (q+B)).1
  simp only [d,add_mul] at he hb
  apply Nat.eq_of_mul_eq_mul_right hB
  rw [add_mul,mul_comm A B]
  omega

variable {X : Type} {C : Stock X → Stock X → Prop} {s t u v : Stock X} {h k : ℕ}

theorem Exec.parallel (hc : ParallelRule C) (a : Exec C h s t) (b : Exec C h u v) :
    Exec C h (s+u) (t+v) := by
  induction a generalizing u v with
  | zero ht =>
    cases b with
    | zero hv => exact .zero (add_le_add ht hv)
  | step _ ha ih =>
    cases b with
    | step b hb => exact .step (ih b) (hc.sum ha hb)

theorem Exec.pad (hc : ParallelRule C) (a : Exec C h s t) (hk : h ≤ k) : Exec C k s t := by
  induction hk with
  | refl => exact a
  | step _ ih => exact .step ih (hc.thin le_rfl)

theorem fixed_input (hc : ParallelRule C) (s t : Stock X) {B A : ℕ} (hB : 0 < B)
    (hr : Exec C h (B • s) (A • t)) (hu : ∀ q p : ℕ, Exec C h (q • s) (p • t) → p*B ≤ q*A) :
    RepeatsAt (fun q p : ℕ => Exec C h (q • s) (p • t)) B A := by
  apply translation hB _ _ hu
  · intro q; exact Exec.pad hc (.zero (by simp)) (Nat.zero_le _)
  · intro q p he; simp only [add_smul]; exact Exec.parallel hc he hr

theorem free_input (hc : ParallelRule C) (s t : Stock X) {B A : ℕ} (hB : 0 < B)
    (hr : Exec C h (B • s) (A • t))
    (hu : ∀ k q p : ℕ, Exec C k (q • s) (p • t) → p*B ≤ q*A) :
    RepeatsAt (fun q p : ℕ => ∃ k, Exec C k (q • s) (p • t)) B A := by
  apply translation hB
  · exact fun _ => ⟨0,.zero (by simp)⟩
  · rintro q p ⟨k,he⟩
    simp only [add_smul]
    exact ⟨max k h, Exec.parallel hc (he.pad hc (le_max_left ..)) (hr.pad hc (le_max_right ..))⟩
  · rintro q p ⟨k,he⟩; exact hu _ _ _ he

end
end ATG.Projective
