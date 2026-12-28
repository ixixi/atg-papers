module

public import ATG.B.Crown
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! The sample and success optima on 128 edges. -/
@[expose] public section
noncomputable section

namespace ATG.B.Crown

open Finset Real
open scoped goldenRatio

def rot (a : ℕ) : ℕ := (a &&& 256) ||| ((a <<< 2) &&& 255) ||| ((a &&& 255) >>> 6)

def mask (i : Fin 64) : ℕ :=
  (rot^[i.val / 16]) ([15,29,89,90,216,156,396,424,184,58,57,281,282,278,277,308][i.val%16]!)

def unionMask (i : Fin 64) := mask i ||| mask (i+1)

def bits (a : ℕ) : Finset (Fin 9) := univ.filter (fun j => a.testBit j.val = true)

theorem bits_sub {a b : ℕ} (ha : a < 512) :
    bits a ⊆ bits b ↔ (a &&& b) = a := by
  simp only [bits,subset_iff,mem_filter,mem_univ,true_and]
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    by_cases hi : i < 9
    · cases he : a.testBit i
      · rfl
      · simp [@h ⟨i,hi⟩ he]
    · have ht : a < 2^i := lt_of_lt_of_le (show a < 2^9 from ha)
        (Nat.pow_le_pow_right (by decide) (by omega))
      simp [Nat.testBit_lt_two_pow ht]
  · intro h i hi
    have e := congrArg (fun z : ℕ => z.testBit i.val) h
    simpa [Nat.testBit_and,hi] using e

set_option maxHeartbeats 4000000 in
theorem masks_checked : ∀ i : Fin 64, mask i < 512 ∧ #(bits (mask i)) = 4 ∧
    #(bits (unionMask i)) = 5 ∧
    ∀ j, (mask i &&& unionMask j) = mask i ↔ i = j ∨ i = j+1 := by
  decide +kernel

theorem nine_design : Design 64 9 4 4 := by
  refine ⟨bits ∘ mask,bits ∘ unionMask,?_,fun i => (masks_checked i).2.1,?_⟩
  · intro i j
    exact (bits_sub (masks_checked i).1).trans ((masks_checked i).2.2.2 j)
  · intro j
    simp [(masks_checked j).2.2.1]

theorem nine_works (P : Law) : Win P 64 9 (128 * (P.x^4 * P.y^4 * P.z)) := by
  simpa [mass,show (2:ℝ)*64 = 128 by norm_num] using realize (by decide) nine_design P

theorem min_nine (P : Law) : IsLeast (sizes P 64) 9 := by
  refine ⟨⟨_,mul_pos (by norm_num)
    (mul_pos (mul_pos (pow_pos P.hx 4) (pow_pos P.hy 4)) P.hz),nine_works P⟩,?_⟩
  rintro t ⟨s,hs,w⟩
  have ht := win_sizes (by decide) hs w
  by_contra! he
  have hall : ∀ i : Fin 9, (i.val+1).choose ((i.val+1)/2) < 2*64 := by decide
  exact (hall ⟨t,he⟩).not_ge ht

def golden : Law :=
  ⟨φ⁻¹^3,φ⁻¹^2,φ⁻¹^2,gold_pos 0,gold_pos 1,gold_pos 2,by linarith [inv_phi_sum,centre_sum]⟩

theorem golden_upper {n t : ℕ} [NeZero n] (hn : 3 ≤ n) {s : ℝ}
    (hs : 0 < s) (w : Win golden n t s) : s ≤ (2*n:ℝ) * (φ⁻¹^(2*t+1)) := by
  obtain ⟨S,T,h,hm⟩ := win_upper hs w
  refine (hm 0).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hc := strict_inc hn h 0
  have ht := card_le_univ (T 0)
  rw [Fintype.card_fin] at ht
  dsimp only [mass,golden]
  rw [← pow_mul,← pow_mul,← pow_mul,← pow_add,← pow_add]
  have hp := inv_pos.mpr goldenRatio_pos
  exact pow_le_pow_of_le_one hp.le (by linarith [inv_phi_sum,sq_nonneg φ⁻¹]) (by omega)

theorem golden_nine : best golden 64 = 128 * (φ⁻¹^19) := by
  have hw : Win golden 64 9 (128 * (φ⁻¹^19)) := by
    have h := nine_works golden
    dsimp only [golden] at h
    rw [← pow_mul,← pow_add,← pow_add] at h
    exact h
  apply le_antisymm _ (win_le_best hw)
  apply csSup_le (show {s | ∃ t, Win golden 64 t s}.Nonempty from ⟨_,9,hw⟩)
  rintro s ⟨t,w⟩
  have hp := inv_pos.mpr goldenRatio_pos
  rcases le_or_gt s 0 with hs|hs
  · exact hs.trans (by positivity)
  have ht := (min_nine golden).2 (show t ∈ sizes golden 64 from ⟨s,hs,w⟩)
  refine (golden_upper (by decide) hs w).trans ?_
  rw [show (2:ℝ)*↑(64:ℕ) = 128 by norm_num]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact pow_le_pow_of_le_one hp.le (by linarith [inv_phi_sum,sq_nonneg φ⁻¹]) (by omega)

end ATG.B.Crown
