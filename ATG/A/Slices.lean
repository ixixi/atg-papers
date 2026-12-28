module

public import ATG.A.Weighted
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Analysis.SpecificLimits.Normed

/-! Weight slices by finite interpolation. A minimal slice costs no
factor, by taking powers before interpolating. -/

@[expose] public section
noncomputable section
namespace ATG.A
open Finset

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] {b : ℝ} {f : Evaluation}

theorem subexponential {x y c d : ℝ} (hy : 0 ≤ y)
    (h : ∀ n : ℕ, 0 < n → x ^ n ≤ (n * c + d) * y ^ n) : x ≤ y := by
  by_contra! hl
  have hx : 0 < x := hy.trans_lt hl
  have hh := (tendsto_pow_const_mul_const_pow_of_lt_one 1 (div_nonneg hy hx.le)
    ((div_lt_one hx).mpr hl)).const_mul c
  have ht := hh.add ((tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hy hx.le)
    ((div_lt_one hx).mpr hl)).const_mul d)
  obtain ⟨n,hn,hn₀⟩ := ((ht.eventually (gt_mem_nhds (show (1:ℝ) > c * 0 + d * 0 by simp))).and
    (Filter.eventually_gt_atTop (0:ℕ))).exists
  have h' : 1 ≤ (n * c + d) * (y / x) ^ n := by
    rw [div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity), one_mul]
    exact h n hn₀
  simp only [pow_one] at hn
  linarith

theorem interpolate_weight {d m : ℕ} (hd : d < m) :
    ∃ w : Fin m → ℂ, ∀ k : ℕ, k < m →
      ∑ t, w t * (t.val : ℂ)^k = if k = d then 1 else 0 := by
  let M := Matrix.vandermonde (fun t : Fin m => (t.val : ℂ))
  have hu : IsUnit M.det := isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr
    (fun _ _ h => Fin.ext (Nat.cast_injective (R := ℂ) h)))
  refine ⟨M⁻¹ ⟨d,hd⟩, fun k hk => ?_⟩
  have hh := congrArg (fun X : Matrix (Fin m) (Fin m) ℂ => X ⟨d,hd⟩ ⟨k,hk⟩)
    (Matrix.nonsing_inv_mul M hu)
  simpa [Matrix.mul_apply, Matrix.one_apply, M, Matrix.vandermonde_apply, Fin.ext_iff,
    eq_comm] using hh

def slice (A : I → ℕ) (B : J → ℕ) (C : K → ℕ) (d : ℕ) (X : Triple I J K) : Triple I J K :=
  fun i j k => if A i + B j + C k = d then X i j k else 0

theorem weighted_sum {L : Type} (hb' : b < 1) (hf : Weighted b f)
    (Y : L → Triple I J K) (s : Finset L) :
    f (∑ t ∈ s, Y t) ≤ ∑ t ∈ s, f (Y t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [weighted_zero hb' hf]
  | @insert t s h ih =>
    rw [sum_insert h,sum_insert h]
    exact (ordinary_add_le hf.1 hf.2.1 _ _).trans (add_le_add le_rfl ih)

theorem slice_bound (hb' : b < 1) (hf : Weighted b f)
    (A : I → ℕ) (B : J → ℕ) (C : K → ℕ) (X : Triple I J K) {d m : ℕ}
    (hd : d < m) (hm : ∀ i j k, A i + B j + C k < m) :
    f (slice A B C d X) ≤ (m : ℝ) * f X := by
  classical
  obtain ⟨w, hw⟩ := interpolate_weight hd
  let Y := fun t : Fin m => localImage
    (fun i x => (w t * (t.val:ℂ)^(A i)) * delta i x)
    (fun j y => (t.val:ℂ)^(B j) * delta j y)
    (fun k z => (t.val:ℂ)^(C k) * delta k z) X
  have he : slice A B C d X = ∑ t,Y t := by
    funext i j k
    have hy (t : Fin m) : Y t i j k =
        (w t * (t.val:ℂ)^(A i + B j + C k)) * X i j k := by
      simp [Y, localImage,delta,mul_ite,ite_mul,pow_add,mul_assoc]
    rw [Finset.sum_apply,Finset.sum_apply,Finset.sum_apply]
    simp only [hy,← sum_mul,hw _ (hm i j k),slice,ite_mul,one_mul,zero_mul]
  rw [he]
  apply (weighted_sum hb' hf Y univ).trans
  calc
    _ ≤ ∑ _t : Fin m, f X := sum_le_sum (fun t _ => hf.1 _ _ _ _)
    _ = _ := by simp

theorem minimum_slice (hb' : b < 1) (hf : Weighted b f)
    (A : I → ℕ) (B : J → ℕ) (C : K → ℕ) (X : Triple I J K) {d : ℕ}
    (hl : ∀ i j k, X i j k ≠ 0 → d ≤ A i + B j + C k) :
    f (slice A B C d X) ≤ f X := by
  classical
  let M := d + ((∑ i,A i) + (∑ j,B j) + ∑ k,C k)
  apply subexponential (c := (M:ℝ)) (d := 1) (weighted_nonneg hb' hf _)
  intro n _
  let a := fun i : Fin n → I => ∑ s, A (i s)
  let u := fun j : Fin n → J => ∑ s, B (j s)
  let v := fun k : Fin n → K => ∑ s, C (k s)
  have he (i j k) : a i + u j + v k = ∑ s, (A (i s) + B (j s) + C (k s)) := by
    simp [a,u,v,sum_add_distrib]
  have hd : n * d < n * M + 1 := Nat.lt_succ_of_le (Nat.mul_le_mul_left n (by unfold M;omega))
  have hm (i j k) : a i + u j + v k < n * M + 1 := by
    rw [he]
    apply Nat.lt_succ_of_le
    calc
      _ ≤ ∑ _s : Fin n,M := by
        apply sum_le_sum
        intro s _
        have hA := single_le_sum (f := A) (by intros; omega) (mem_univ (i s))
        have hB := single_le_sum (f := B) (by intros; omega) (mem_univ (j s))
        have hC := single_le_sum (f := C) (by intros; omega) (mem_univ (k s))
        unfold M
        omega
      _ = _ := by simp
  have hp : coordinates n (slice A B C d X) = slice a u v (n*d) (coordinates n X) := by
    funext i j k
    by_cases hn : ∀ s : Fin n, X (i s) (j s) (k s) ≠ 0
    · have hle (s : Fin n) (_ : s ∈ univ) := hl _ _ _ (hn s)
      have hiff := sum_eq_sum_iff_of_le hle
      simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mem_univ,forall_true_left] at hiff
      by_cases h : a i + u j + v k = n*d
      · have hh := hiff.mp ((he i j k).symm.trans h).symm
        simp [slice,coordinates,h,← hh]
      rw [slice,ite_eq_right h,coordinates]
      obtain ⟨s,hs⟩ : ∃ s, d ≠ A (i s) + B (j s) + C (k s) := by
        by_contra! hh
        exact h ((he i j k).trans (hiff.mpr hh).symm)
      exact prod_eq_zero (mem_univ s) (by simp [slice,Ne.symm hs])
    push Not at hn
    obtain ⟨s,hs⟩ := hn
    have hx : coordinates n X i j k = 0 := prod_eq_zero (mem_univ s) hs
    rw [slice,hx,ite_self]
    exact prod_eq_zero (mem_univ s) (by simp [slice,hs])
  rw [← weighted_power hf,← weighted_power hf,hp]
  simpa using slice_bound hb' hf a u v (coordinates n X) hd hm

end ATG.A
