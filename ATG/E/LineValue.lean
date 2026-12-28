module

public import ATG.E.LineRank
public import ATG.E.Gain

/-! A potential for every exact line operation on the six-letter grid. -/

@[expose] public section

namespace ATG.Projective
open Finset Matrix

/-- Base-five digits count the letters of types c,c,a,b,u,v. -/
def typeCode (w : Quad) (z : Letter → ℕ) : ℕ :=
  z w.1 + z w.2.1 + z w.2.2.1 + z w.2.2.2

def wordWeight (w : Quad) : ℕ :=
  let k := min (typeCode w ![1,1,5,25,125,625]) (typeCode w ![1,1,25,5,625,125])
  if k = 4 then 22 else -- cccc
  if k = 20 then 31 else -- aaaa
  if k = 8 then 31 else -- ccca
  if k = 40 then 51 else -- aaab
  if k = 128 then 20 else -- cccu
  if k = 140 then 20 else -- aaau
  if k = 12 then 31 else -- ccaa
  if k = 200 then 31 else -- aaav
  if k = 32 then 50 else -- ccab
  if k = 60 then 62 else -- aabb
  if k = 132 then 20 else -- ccau
  if k = 160 then 26 else -- aabu
  if k = 152 then 30 else -- ccav
  if k = 180 then 36 else -- aabv
  if k = 252 then 10 else -- ccuu
  if k = 260 then 6 else -- aauu
  if k = 752 then 20 else -- ccuv
  if k = 760 then 20 else -- aauv
  if k = 16 then 31 else -- caaa
  if k = 300 then 16 else -- aavv
  if k = 36 then 51 else -- caab
  if k = 280 then 10 else -- abuu
  if k = 136 then 20 else -- caau
  if k = 780 then 26 else -- abuv
  if k = 176 then 31 else -- caav
  if k = 380 then 6 else -- auuu
  if k = 156 then 26 else -- cabu
  if k = 880 then 8 else -- auuv
  if k = 256 then 6 else -- cauu
  if k = 900 then 18 else -- auvv
  if k = 756 then 20 else -- cauv
  if k = 400 then 9 else -- avvv
  if k = 276 then 15 else -- cavv
  if k = 500 then 4 else -- uuuu
  if k = 376 then 9 else -- cuuu
  if k = 1000 then 10 else -- uuuv
  if k = 876 then 10 else -- cuuv
  if k = 1500 then 10 else -- uuvv
  0

def worth (p : Quad → ℕ) := ∑ w, wordWeight w * p w

def lineWeight (j : Fin 4) (t : Triple) (a : Letter) := wordWeight (place4 j t a)

set_option maxHeartbeats 8000000 in
theorem weight_valid : ∀ (j : Fin 4) (b c e : Letter),
    (∑ a, variation (lineWeight j (b,c,e) 0) (lineWeight j (b,c,e) a)) ≤
      lineWeight j (b,c,e) 0 := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem weight_totals :
    volume4 (fun w => wordWeight w * fourth firstSet w) = 5047 ∧
    volume4 (fun w => wordWeight w * fourth secondSet w) = 5047 ∧
    volume4 (fun w => wordWeight w * fourth outputSet w) = 10010 := by decide +kernel

theorem worth_fourth (S : Letter → Bool) :
    worth (fourth S) = volume4 (fun w => wordWeight w * fourth S w) := by
  simp only [worth, volume4, Fintype.sum_prod_type]

theorem worth_launch (q : ℕ) : worth (launch q) = 10094 * q := by
  have h := weight_totals
  rw [← worth_fourth, ← worth_fourth, ← worth_fourth] at h
  calc
    _ = (worth (fourth firstSet) + worth (fourth secondSet)) * q := by
      simp only [worth, launch, add_mul, Finset.sum_mul, ← sum_add_distrib]
      apply Finset.sum_congr rfl
      intro w _
      ring
    _ = _ := by rw [h.1,h.2.1]

theorem worth_goal (p : ℕ) : worth (goal4 p) = 10010 * p := by
  rw [← weight_totals.2.2, ← worth_fourth]
  simp only [worth, goal4, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro w _
  ring

def rotateEquiv (j : Fin 4) : Quad ≃ Quad where
  toFun := rotate4 (-j)
  invFun := rotate4 j
  left_inv := by intro w; fin_cases j <;> rfl
  right_inv := rotate4_back j

theorem worth_line (j : Fin 4) (t : Triple) (s : Letter → ℕ) :
    worth (extend4 j t s) = ∑ a, lineWeight j t a * s a := by
  have h (w : Quad) : rotate4 j (rotateEquiv j w) = w := (rotateEquiv j).left_inv w
  unfold worth
  rw [← Equiv.sum_comp (rotateEquiv j), Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  rw [Fintype.sum_eq_single t]
  · simp only [extend4, h, ite_true]; rfl
  · intro u hu
    simp [extend4, h, Ne.symm hu]

theorem worth_add (s t : Quad → ℕ) : worth (s + t) = worth s + worth t := by
  simp [worth, mul_add, Finset.sum_add_distrib]

variable {K : Type*} [Field K] {D : Letter → Plane K}

theorem Routine.nonincrease (hd : Six D) {s t : Quad → ℕ} (h : Routine D s t) :
    worth t ≤ worth s := by
  induction h with
  | line j t h =>
    rw [worth_line, worth_line]
    exact line_value hd h (lineWeight j t) (weight_valid j t.1 t.2.1 t.2.2)
  | keep => exact le_rfl
  | parallel _ _ a b =>
    rw [worth_add, worth_add]
    exact Nat.add_le_add a b
  | compose _ _ a b => exact b.trans a

theorem sharp_line_bound (hd : Six D) {q p : ℕ} (h : Routine D (launch q) (goal4 p)) :
    715 * p ≤ 721 * q := by
  have hh := h.nonincrease hd
  rw [worth_launch, worth_goal] at hh
  omega

theorem sharp_line_gain (hd : Six D) :
    Routine D (launch 34320) (goal4 34608) ∧
      715 * 34608 = 721 * 34320 ∧ 34320 < 34608 :=
  ⟨gainRoutine hd, by decide⟩

end ATG.Projective
