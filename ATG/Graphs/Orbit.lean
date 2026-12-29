module

public import ATG.Graphs.Harmonic
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! Finite Fourier interpolation of a column list from a single orbit. -/

@[expose] public section
noncomputable section
namespace ATG.Graphs

open ATG.A Finset Real

variable {m : ℕ} [NeZero m]

def phase (x : ZMod m) : ℂ :=
  Complex.exp (2 * π * Complex.I * x.val / m)

theorem phase_nat (a : ℕ) :
    phase (a : ZMod m) = Complex.exp (2 * π * Complex.I * a / m) := by
  have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have he : (a:ℂ) = ↑(a%m) + (m:ℂ) * ↑(a/m) := by exact_mod_cast (Nat.mod_add_div a m).symm
  rw [phase, ZMod.val_natCast]
  conv_rhs => rw [he]
  rw [show 2 * (π:ℂ) * Complex.I * (↑(a % m) + (m:ℂ) * ↑(a/m)) / m =
      2 * π * Complex.I * ↑(a % m) / m + ↑(a/m) * (2 * π * Complex.I) by field_simp,
    Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

theorem phase_add (x y : ZMod m) : phase (x+y) = phase x * phase y := by
  have h := phase_nat (m := m) (x.val + y.val)
  rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, Nat.cast_add, mul_add,
    add_div, Complex.exp_add] at h
  exact h

omit [NeZero m] in
@[simp] theorem phase_zero : phase (0 : ZMod m) = 1 := by simp [phase]

theorem phase_eq_one (x : ZMod m) : phase x = 1 ↔ x = 0 := by
  rw [phase, Complex.exp_two_pi_mul_I_mul_div_eq_one_iff (NeZero.ne m),
    ← ZMod.natCast_eq_zero_iff, ZMod.natCast_zmod_val]

theorem phase_sum (x : ZMod m) :
    ∑ v, phase (v*x) = if x = 0 then (m:ℂ) else 0 := by
  by_cases h : x = 0
  · simp [h,ZMod.card]
  rw [ite_eq_right h]
  have hn := mt (phase_eq_one x).mp h
  apply eq_zero_of_mul_eq_self_left hn
  rw [mul_sum]
  exact Fintype.sum_equiv (Equiv.addLeft (1:ZMod m)) _ _ (by
    intro v
    simp [add_mul, phase_add])

theorem phase_double (a : ℕ) :
    phase (2 * (a : ZMod (2*m))) = phase (a : ZMod m) := by
  rw [show 2 * (a : ZMod (2*m)) = ↑(2*a) by push_cast; rfl, phase_nat, phase_nat]
  push_cast
  congr 1
  ring

theorem interpolation {D : Type} [Fintype D] (e : D → ZMod m) (he : Function.Injective e)
    (u : D → ℂ) :
    ∃ w : ZMod m → ℂ, ∀ d, ∑ v, w v * phase (v * e d) = u d := by
  classical
  refine ⟨fun v => ∑ c, (u c / m) * phase (v * -e c), fun d => ?_⟩
  simp only [sum_mul, mul_assoc, ← phase_add, ← mul_add]
  rw [sum_comm]
  simp only [← mul_sum, phase_sum]
  rw [sum_eq_single d]
  · have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
    simp [hm]
  · intro c _ hc
    have hn : -e c + e d ≠ 0 := by
      rw [Ne, neg_add_eq_zero]
      exact fun h => hc (he h)
    simp [hn]
  · simp

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def orbitList (s : J → ZMod m) : Matrix J (ZMod m) ℂ :=
  Matrix.of fun j v => phase (v * s j)

def sampleList (s : J → ZMod m) (a : I → ZMod m) : Matrix J I ℂ :=
  Matrix.of fun j i => phase (a i * s j)

omit [DecidableEq J] in
theorem phase_positive {U : Type} [Fintype U] [DecidableEq U] [Nonempty U] [Nonempty J]
    {f : Evaluation} (hf : LocalRules f) (s : J → ZMod m) (a : U → ZMod m) :
    0 < f (listTensor (sampleList s a)) := by
  obtain ⟨x⟩ := ‹Nonempty U›
  obtain ⟨y⟩ := ‹Nonempty J›
  refine zero_lt_one.trans_le (one_le_price hf.1 hf.2.2 ?_)
  intro h
  have he := congrFun (congrFun (congrFun h x) x) y
  simp [listTensor, sampleList, phase, Complex.exp_ne_zero] at he

theorem orbit_cover [Nonempty I] [Nonempty J] {f : Evaluation} (hf : LocalRules f)
    (hp : Multiplicative f) (s : J → ZMod m) (a : I → ZMod m) :
    bits (f (listTensor (sampleList s a))) + logb 2 m ≤
      bits (f (listTensor (orbitList s))) + logb 2 (Fintype.card I) := by
  let e := fun p : I × ZMod m => (a p.1 + p.2, p.1)
  have he : Function.Injective e := by
    rintro ⟨i,b⟩ ⟨j,c⟩ h
    simp only [e, Prod.mk.injEq] at h
    obtain ⟨h,rfl⟩ := h
    simp [add_left_cancel h]
  let S := fun b : ZMod m => fun j k : J => if j = k then phase (-(b*s j)) else 0
  have h : ∀ i b j, (1:ℂ) * ∑ k, S b j k * orbitList s k (e (i,b)).1 = sampleList s a j i := by
    intro i b j
    simp [S, e, orbitList, sampleList, ite_mul, ← phase_add, add_mul]
  simpa only [ZMod.card] using covered_columns hf hp (orbitList s) (sampleList s a)
    e he (fun _ => 1) S h (phase_positive hf s id) (phase_positive hf s a)

end ATG.Graphs
