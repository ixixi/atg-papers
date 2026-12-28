module

public import ATG.E.LineRank

/-! An exact transformation on a six-letter line is a disjoint union of
unit-loss moves and unchanged letters. We extract one move at a time,
carrying a remainder modulo the remaining loss. No field extension is used. -/

@[expose] public section

namespace ATG.Projective
open Matrix Finset

/-- The digits 0, 1, 2 represent the signed changes -1, 0, 1. -/
def signMove (d : Letter → Fin 3) : Op :=
  let l : List Letter := [0,1,2,3,4,5]
  match l.filter (fun i => d i == 2), l.filter (fun i => d i == 0) with
  | [a], [] => .drop a
  | [a,b], [t] => .pair a b t
  | [a,b,c], [t,u] => .triple a b c t u
  | _, _ => .drop 0

def Elementary (o : Op) : Prop :=
  o.good ∧ (∀ i, o.takeAt i + o.putAt i ≤ 1) ∧
    (∑ i, o.takeAt i) = (∑ i, o.putAt i) + 1

instance elementaryDec (o : Op) : Decidable (Elementary o) := by
  unfold Elementary
  infer_instance

set_option maxHeartbeats 8000000 in
theorem signMove_valid : ∀ a b c d e f : Fin 3,
    a.val+b.val+c.val+d.val+e.val+f.val = 7 →
    let v := ![a,b,c,d,e,f]
    let o := signMove v
    Elementary o ∧ (∀ i, o.takeAt i = (v i).val-1 ∧ o.putAt i = 1-(v i).val) := by
  decide +kernel

def Remains (s t L a b : ℕ) : Prop :=
  a ≤ s ∧ b ≤ t ∧ s-a ≤ t-b+L ∧ t-b ≤ s-a+L

theorem carry_digit {s t L r : ℕ} (hr : r < L+1)
    (h : s ≤ t+(L+1) ∧ t ≤ s+(L+1)) :
    ∃ (d : Fin 3) (u : ℕ), u < L+1 ∧
      r+s+(L+1) = t+u+d.val*(L+1) ∧ Remains s t L (d.val-1) (1-d.val) := by
  by_cases hp : t+(L+1) ≤ r+s
  · refine ⟨2,r+s-t-(L+1),?_⟩
    change _ ∧ _ = _ + 2*(L+1) ∧ Remains s t L 1 0
    unfold Remains
    omega
  by_cases hn : r+s < t
  · refine ⟨0,r+s+(L+1)-t,?_⟩
    change _ ∧ _ = _ + 0*(L+1) ∧ Remains s t L 0 1
    unfold Remains
    omega
  · refine ⟨1,r+s-t,?_⟩
    change _ ∧ _ = _ + 1*(L+1) ∧ Remains s t L 0 0
    unfold Remains
    omega

theorem carry_sum {a L r : ℕ} (hr : r < L+1) (ha : a*(L+1)+r = 7*(L+1)) : a = 7 := by
  rcases lt_trichotomy a 7 with h|h|h
  · have := Nat.mul_le_mul_right (L+1) (show a ≤ 6 by omega)
    omega
  · exact h
  · have := Nat.mul_le_mul_right (L+1) (show 8 ≤ a by omega)
    omega

variable {s t : Letter → ℕ} {L : ℕ}

set_option maxHeartbeats 2000000 in
theorem peel_move (hs : (∑ i, s i) = (∑ i, t i)+(L+1))
    (h : ∀ i, s i ≤ t i+(L+1) ∧ t i ≤ s i+(L+1)) :
    ∃ o : Op, Elementary o ∧ ∀ i, Remains (s i) (t i) L (o.takeAt i) (o.putAt i) := by
  obtain ⟨a,r₁,h₁,e₁,g₁⟩ := carry_digit (Nat.succ_pos L) (h 0)
  obtain ⟨b,r₂,h₂,e₂,g₂⟩ := carry_digit h₁ (h 1)
  obtain ⟨c,r₃,h₃,e₃,g₃⟩ := carry_digit h₂ (h 2)
  obtain ⟨d,r₄,h₄,e₄,g₄⟩ := carry_digit h₃ (h 3)
  obtain ⟨e,r₅,h₅,e₅,g₅⟩ := carry_digit h₄ (h 4)
  obtain ⟨f,r₆,h₆,e₆,g₆⟩ := carry_digit h₅ (h 5)
  have eq : a.val+b.val+c.val+d.val+e.val+f.val = 7 := by
    apply carry_sum h₆
    simp only [add_mul]
    simp [Fin.sum_univ_succ] at hs
    omega
  obtain ⟨hv,hm⟩ := signMove_valid a b c d e f eq
  refine ⟨_,hv,fun i => ?_⟩
  rw [(hm i).1,(hm i).2]
  fin_cases i
  · exact g₁
  · exact g₂
  · exact g₃
  · exact g₄
  · exact g₅
  · exact g₆

inductive Split : ℕ → (Letter → ℕ) → (Letter → ℕ) → Prop
  | keep (s : Letter → ℕ) : Split 0 s s
  | add (o : Op) (ho : Elementary o) {s t : Letter → ℕ} {L : ℕ}
      (a : Split L s t) : Split (L+1) (o.takeAt + s) (o.putAt + t)

theorem line_decompose (hs : (∑ i, s i) = (∑ i, t i)+L)
    (h : ∀ i, s i ≤ t i+L ∧ t i ≤ s i+L) : Split L s t := by
  induction L generalizing s t with
  | zero =>
    have ht : s = t := funext fun i => by have := h i; omega
    exact ht ▸ Split.keep s
  | succ L ih =>
    obtain ⟨o,ho,hg⟩ := peel_move hs h
    have eqs : o.takeAt + (s-o.takeAt) = s :=
      funext fun i => Nat.add_sub_of_le (hg i).1
    have eqt : o.putAt + (t-o.putAt) = t :=
      funext fun i => Nat.add_sub_of_le (hg i).2.1
    have hm : (∑ i, (s-o.takeAt) i) = (∑ i, (t-o.putAt) i)+L := by
      rw [← eqs,← eqt] at hs
      simp only [Pi.add_apply, sum_add_distrib] at hs
      have := ho.2.2
      omega
    exact eqs ▸ eqt ▸ Split.add o ho (ih hm fun i => (hg i).2.2)

variable {K : Type*} [Field K] {D : Letter → Plane K}

theorem Split.realizes (hd : Six D) (h : Split L s t) : Realizes K D s t := by
  induction h with
  | keep s => exact realizes_keep D s
  | add o ho _ ih => exact (op_realizes hd o ho.1).parallel ih

theorem line_iff (hd : Six D) :
    Realizes K D s t ↔ ∃ L : ℕ, (∑ i, s i) = (∑ i, t i)+L ∧
      ∀ i, s i ≤ t i+L ∧ t i ≤ s i+L := by
  constructor
  · intro a
    obtain ⟨h₁,h₂⟩ := line_losses hd a
    obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le h₁
    exact ⟨n,hn,fun i => by have := h₂ i; omega⟩
  · rintro ⟨_,h₁,h₂⟩
    exact (line_decompose h₁ h₂).realizes hd

end ATG.Projective
