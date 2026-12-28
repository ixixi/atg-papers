module

public import ATG.A.Probes

/-! An alternating integer polynomial vanishing at prescribed rational
probes after a change of variable. Repeated factors permit shorter lists. -/

@[expose] public section
noncomputable section
namespace ATG.A
open Finset

def probeCoeff : List ℕ → ℕ → ℕ
  | [], i => if i = 0 then 1 else 0
  | _ :: _, 0 => 1
  | a :: l, i + 1 => probeCoeff l (i+1) + a * probeCoeff l i

theorem probeCoeff_zero (l : List ℕ) : probeCoeff l 0 = 1 := by
  cases l <;> simp [probeCoeff]

theorem probeCoeff_range (l : List ℕ) (hl : ∀ a ∈ l, 0 < a) (i : ℕ) :
    0 < probeCoeff l i ↔ i ≤ l.length := by
  induction l generalizing i with
  | nil => cases i <;> simp [probeCoeff]
  | cons a l ih =>
    cases i with
    | zero => simp [probeCoeff]
    | succ i =>
      have h := ih (fun b hb => hl b (List.mem_cons_of_mem _ hb))
      rw [probeCoeff,List.length_cons,Nat.succ_le_succ_iff]
      constructor
      · intro hi
        by_contra hn
        have hz := Nat.eq_zero_of_not_pos (mt (h i).mp hn)
        have hz' := Nat.eq_zero_of_not_pos (mt (h (i+1)).mp (by omega))
        simp [hz,hz'] at hi
      exact fun hi => Nat.add_pos_right _ (Nat.mul_pos (hl a (by simp)) ((h i).mpr hi))

theorem probe_product (l : List ℕ) (hl : ∀ a ∈ l, 0 < a) (x : ℝ) :
    ∑ i ∈ range (l.length + 1), (probeCoeff l i:ℝ) * (-x)^i =
      (l.map (fun a : ℕ => 1 - (a:ℝ) * x)).prod := by
  induction l with
  | nil => simp [probeCoeff]
  | cons a l ih =>
    have ht : ∀ b ∈ l, 0 < b := fun b hb => hl b (List.mem_cons_of_mem _ hb)
    have hz := Nat.eq_zero_of_not_pos (mt (probeCoeff_range l ht (l.length+1)).mp (by omega))
    have he (i : ℕ) : (probeCoeff (a :: l) (i+1):ℝ) * (-x)^(i+1) =
        (probeCoeff l (i+1):ℝ) * (-x)^(i+1) -
        (a:ℝ) * x * ((probeCoeff l i:ℝ) * (-x)^i) := by
      rw [probeCoeff,pow_succ]
      push_cast
      ring
    rw [List.length_cons,List.map_cons,List.prod_cons,← ih ht,sum_range_succ']
    simp only [he,probeCoeff_zero,sum_sub_distrib,← mul_sum]
    have hu := sum_range_succ' (fun i => (probeCoeff l i:ℝ) * (-x)^i) (l.length+1)
    rw [sum_range_succ _ (l.length+1),hz,probeCoeff_zero] at hu
    push_cast at hu ⊢
    linarith

theorem parity_sum (f : ℕ → ℝ) (x : ℝ) (k : ℕ) :
    ∑ i ∈ range (2*k), f i * (-x)^i =
      (∑ j : Fin k, f (2*j.val) * x^(2*j.val)) -
      (∑ j : Fin k, f (2*j.val+1) * x^(2*j.val+1)) := by
  rw [Fin.sum_univ_eq_sum_range (fun j => f (2*j) * x^(2*j)),
    Fin.sum_univ_eq_sum_range (fun j => f (2*j+1) * x^(2*j+1))]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,sum_range_succ,sum_range_succ,ih,sum_range_succ,sum_range_succ]
    rw [pow_succ (-x),pow_mul (-x),neg_sq,pow_succ x,pow_mul x]
    ring

theorem common_denominator (B : Finset ℚ) (hB : ∀ s ∈ B, 0 ≤ s) :
    ∃ D : ℕ, 0 < D ∧ ∀ s ∈ B, ∃ n : ℕ, (D:ℝ) * (s:ℝ) = n := by
  refine ⟨∏ s ∈ B, s.den,prod_pos (fun s _ => s.den_pos),?_⟩
  intro s hs
  obtain ⟨k,hk⟩ := dvd_prod_of_mem Rat.den hs
  refine ⟨k*s.num.toNat,?_⟩
  have hn : (s.num.toNat:ℝ) = s.num := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr (hB s hs))
  rw [hk,Rat.cast_def,Nat.cast_mul,Nat.cast_mul,hn]
  have h : (s.den:ℝ) ≠ 0 := by exact_mod_cast s.den_pos.ne'
  field_simp

theorem prescribed_polynomial (B : Finset ℚ) (hB : ∀ s ∈ B, 0 ≤ s)
    {k : ℕ} (hk : B.card < 2*k) :
    ∃ (D : ℕ) (a : ℕ → ℕ), 0 < D ∧ (∀ i, i < 2*k → 0 < a i) ∧
      ∀ s ∈ B, ∑ i ∈ range (2*k), (a i:ℝ) * (-((2:ℝ) ^ D)⁻¹ ^ (s:ℝ))^i = 0 := by
  obtain ⟨D,hD,hd⟩ := common_denominator B hB
  choose! n hn using hd
  let l := (B.toList.map fun s => 2 ^ (n s)) ++ List.replicate (2*k - 1 - B.card) 1
  have hl : l.length + 1 = 2*k := by
    simp only [l,List.length_append,List.length_map,length_toList,List.length_replicate]
    omega
  have hp (x : ℕ) (hx : x ∈ l) : 0 < x := by
    rcases List.mem_append.mp hx with h|h
    · obtain ⟨s,_,rfl⟩ := List.mem_map.mp h
      positivity
    have he := (List.mem_replicate.mp h).2
    omega
  refine ⟨D,probeCoeff l,hD,fun i hi => (probeCoeff_range l hp i).mpr (by omega),?_⟩
  intro s hs
  rw [← hl,probe_product l hp]
  have hh : 2 ^ n s ∈ l :=
    List.mem_append_left _ (List.mem_map.mpr ⟨s,mem_toList.mpr hs,rfl⟩)
  apply List.prod_eq_zero
  apply List.mem_map.mpr
  refine ⟨_,hh,?_⟩
  rw [Real.inv_rpow (by positivity),← Real.rpow_natCast_mul (by norm_num),hn s hs,
    Real.rpow_natCast]
  push_cast
  rw [mul_inv_cancel₀ (by positivity),sub_self]

end ATG.A
