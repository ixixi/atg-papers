module

public import ATG.A.Recovery
public import Mathlib.Analysis.Calculus.LocalExtr.Rolle

/-! Exact probes at arbitrary positions. The endpoint values refer to
the continuous extension of the exponential sum over positive levels. -/

@[expose] public section
noncomputable section
namespace ATG.A
open Finset

theorem interlace_zeros {f g : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (g x) x)
    (B : Finset ℝ) (hz : ∀ x ∈ B, f x = 0) :
    ∃ D : Finset ℝ, B.card ≤ D.card + 1 ∧ ∀ x ∈ D, g x = 0 := by
  rcases B.eq_empty_or_nonempty with rfl|hB
  · exact ⟨∅,by simp,by simp⟩
  let A := B.erase (B.max' hB)
  have h (x : ℝ) (hx : x ∈ A) :
      ∃ y, x < y ∧ g y = 0 ∧ ∀ z ∈ B, x < z → y < z := by
    have hx' := mem_erase.mp hx
    let T := B.filter (x < ·)
    have hT : T.Nonempty := ⟨_,mem_filter.mpr ⟨B.max'_mem hB,
      lt_of_le_of_ne (B.le_max' x hx'.2) hx'.1⟩⟩
    have hm := mem_filter.mp (T.min'_mem hT)
    obtain ⟨y,hy,hy'⟩ := exists_hasDerivAt_eq_zero (f := f) (f' := g) hm.2
      (continuous_iff_continuousAt.mpr fun s => (hf s).continuousAt).continuousOn
      ((hz x hx'.2).trans (hz _ hm.1).symm) (fun s _ => hf s)
    exact ⟨y,hy.1,hy',fun z h₁ h₂ => hy.2.trans_le (T.min'_le z (mem_filter.mpr ⟨h₁,h₂⟩))⟩
  choose! w hw using h
  have hl (x : ℝ) (hx : x ∈ A) (z : ℝ) (hz : z ∈ A) (h : x < z) :
      w x < w z := ((hw x hx).2.2 z (mem_erase.mp hz).2 h).trans (hw z hz).1
  have hi : Set.InjOn w ↑A := by
    intro x hx z hz he
    exact le_antisymm (not_lt.mp fun h => (hl z hz x hx h).ne he.symm)
      (not_lt.mp fun h => (hl x hx z hz h).ne he)
  refine ⟨A.image w,?_,?_⟩
  · rw [card_image_iff.mpr hi,show A = B.erase (B.max' hB) from rfl,card_erase_of_mem (B.max'_mem hB)]
    omega
  intro x hx
  obtain ⟨z,hz',rfl⟩ := mem_image.mp hx
  exact (hw z hz').2.1

theorem distinct_zeros (S B : Finset ℝ) (m : ℝ → ℝ)
    (hs : ∀ t ∈ S, 0 < t) (hn : ∃ t ∈ S, m t ≠ 0)
    (hz : ∀ s ∈ B, ∑ t ∈ S, m t * t ^ s = 0) : B.card < S.card := by
  induction S using Finset.induction_on generalizing B m with
  | empty => simp at hn
  | @insert a S ha ih =>
    rw [card_insert_of_notMem ha]
    have hp := hs a (mem_insert_self _ _)
    have ht (t) (h : t ∈ S) := hs t (mem_insert_of_mem h)
    by_cases he : ∃ t ∈ S, m t ≠ 0
    · let u := fun t => Real.log t - Real.log a
      let n := fun t => m t * u t
      let f := fun x : ℝ => m a + ∑ t ∈ S, m t * Real.exp (u t * x)
      let g := fun x : ℝ => ∑ t ∈ S, n t * Real.exp (u t * x)
      have hd (x) : HasDerivAt f (g x) x := by
        apply HasDerivAt.const_add
        apply HasDerivAt.fun_sum
        intro t _
        have h := (((hasDerivAt_id' x).const_mul (u t)).exp).const_mul (m t)
        simp only [mul_one] at h
        convert h using 1
        unfold n
        ring
      have hc (t x : ℝ) (h : t ∈ S) :
          Real.exp (u t * x) * a ^ x = t ^ x := by
        rw [Real.rpow_def_of_pos hp,Real.rpow_def_of_pos (ht _ h),← Real.exp_add]
        congr 1
        unfold u
        ring
      have hf (x) (hx : x ∈ B) : f x = 0 := by
        apply (mul_eq_zero.mp (show f x * a ^ x = 0 from ?_)).resolve_right
          (Real.rpow_pos_of_pos hp x).ne'
        rw [← hz x hx,sum_insert ha]
        unfold f
        rw [add_mul,sum_mul]
        congr 1
        exact sum_congr rfl fun t h => by rw [mul_assoc,hc t _ h]
      obtain ⟨D,hD,hD'⟩ := interlace_zeros hd B hf
      have hn' : ∃ t ∈ S, n t ≠ 0 := by
        obtain ⟨t,h,h'⟩ := he
        exact ⟨t,h,mul_ne_zero h' (sub_ne_zero.mpr fun hh =>
          ha ((Real.log_injOn_pos (ht t h) hp hh) ▸ h))⟩
      have hz' (x) (hx : x ∈ D) : ∑ t ∈ S, n t * t ^ x = 0 := by
        rw [← zero_mul (a ^ x),← hD' x hx]
        unfold g
        rw [sum_mul]
        exact sum_congr rfl fun t h => by rw [mul_assoc (n t),hc t _ h]
      exact lt_of_le_of_lt hD (Nat.succ_lt_succ (ih D n ht hn' hz'))
    push Not at he
    have hne : m a ≠ 0 := by
      obtain ⟨t,h,h'⟩ := hn
      rcases mem_insert.mp h with rfl|h
      · exact h'
      exact (h' (he t h)).elim
    have hB : B = ∅ := eq_empty_iff_forall_notMem.mpr fun s h => by
      have hh := hz s h
      rw [sum_insert ha,sum_eq_zero (fun t h => by rw [he t h,zero_mul]),add_zero] at hh
      exact mul_ne_zero hne (Real.rpow_pos_of_pos hp s).ne' hh
    simp [hB]

end ATG.A
