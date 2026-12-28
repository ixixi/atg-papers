module

public import ATG.E.Labels

/-! Homogeneous interpolation on two and three distinct projective points. -/

@[expose] public section

namespace ATG.Projective
open Matrix

variable {K : Type*} [Field K]

def bracket (u v : Plane K) : K := u false * v true - u true * v false

theorem bracket_swap (u v : Plane K) : bracket v u = -bracket u v := by
  unfold bracket
  ring

theorem bracket_ne {u v : Plane K} (h : bracket u v ≠ 0) : bracket v u ≠ 0 := by
  rw [bracket_swap u v]
  exact neg_ne_zero.mpr h

theorem config_bracket {x : Fin 4 → Plane K} (hx : Configuration x)
    (a b : Fin 4) (h : a ≠ b) : bracket (x a) (x b) ≠ 0 := by
  intro he
  obtain ⟨c,hc⟩ := perp_zero (x := x a) (hx.1 b)
    (by simpa [bracket,perp,sub_eq_add_neg] using he)
  exact h (hx.2 a b c hc)

theorem resolve_pair {a b : Plane K} (hab : bracket a b ≠ 0) (t : Plane K) :
    (bracket t b / bracket a b) • a + (bracket a t / bracket a b) • b = t := by
  funext k
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  field_simp
  cases k <;> unfold bracket <;> ring

def quad (t a b c : Plane K) := bracket t b * bracket t c / (bracket a b * bracket a c)

set_option maxHeartbeats 1600000 in
theorem resolve_triple {a b c : Plane K} (hab : bracket a b ≠ 0) (hac : bracket a c ≠ 0)
    (hbc : bracket b c ≠ 0) (t u : Plane K) :
    (quad t a b c * bracket a u) • a +
    ((quad t b a c * bracket b u) • b + (quad t c a b * bracket c u) • c) =
      bracket t u • t := by
  funext k
  simp only [quad, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    bracket_swap a b, bracket_swap a c, bracket_swap b c]
  field_simp
  cases k <;> unfold bracket <;> ring

theorem moves_pair {a b : Plane K} (hab : bracket a b ≠ 0) (t : Plane K) :
    Moves K ![a,b] ![t] := by
  refine ⟨of fun _ => ![bracket t b / bracket a b, bracket a t / bracket a b],
    of fun _ _ => 1, fun i j => ?_⟩
  fin_cases i
  fin_cases j
  simpa [image,Fin.sum_univ_succ] using resolve_pair hab t

theorem interpolate_row {a b c : Plane K} (hab : bracket a b ≠ 0) (hac : bracket a c ≠ 0)
    (hbc : bracket b c ≠ 0) (t u v : Plane K) :
    (quad t a b c * (bracket a v / bracket u v)) • a +
    ((quad t b a c * (bracket b v / bracket u v)) • b +
     (quad t c a b * (bracket c v / bracket u v)) • c) =
    (bracket t v / bracket u v) • t := by
  have h := congrArg ((bracket u v)⁻¹ • ·) (resolve_triple hab hac hbc t v)
  simp only [smul_add, smul_smul] at h
  simp only [div_eq_mul_inv]
  convert h using 1 <;> ac_rfl

theorem moves_triple {a b c u v : Plane K} (hab : bracket a b ≠ 0) (hac : bracket a c ≠ 0)
    (hbc : bracket b c ≠ 0) (huv : bracket u v ≠ 0) :
    Moves K ![a,b,c] ![u,v] := by
  let A : Matrix (Fin 2) (Fin 3) K := of fun i =>
    let t := ![u,v] i
    ![quad t a b c, quad t b a c, quad t c a b]
  let B : Matrix (Fin 2) (Fin 3) K := of fun i j =>
    let d := ![u,v] i
    let e := ![v,u] i
    bracket (![a,b,c] j) e / bracket d e
  refine ⟨A,B,fun i j => ?_⟩
  have h0 (x : Plane K) : bracket x x = 0 := by simp [bracket,mul_comm]
  fin_cases i <;> fin_cases j
  · simpa [A,B,image,Fin.sum_univ_succ,huv] using interpolate_row hab hac hbc u u v
  · simpa [A,B,image,Fin.sum_univ_succ,h0] using interpolate_row hab hac hbc u v u
  · simpa [A,B,image,Fin.sum_univ_succ,h0] using interpolate_row hab hac hbc v u v
  · simpa [A,B,image,Fin.sum_univ_succ,bracket_ne huv] using interpolate_row hab hac hbc v v u

end ATG.Projective
