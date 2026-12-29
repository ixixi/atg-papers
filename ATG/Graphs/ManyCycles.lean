module

public import ATG.Graphs.CycleNumber
public import ATG.Graphs.Gray
public import Mathlib.Data.Nat.GCD.BigOperators

/-! Exact product identities and the comparison for every pairwise coprime family. -/

@[expose] public section
noncomputable section
namespace ATG.Graphs

open ATG.A ATG.Types Filter Topology Real Finset Equiv
open scoped Classical

variable {m n : ℕ} [NeZero m] [NeZero n] {J K : Type} [Fintype J] [Fintype K]
  [Nonempty J] [Nonempty K] {f : Evaluation}

theorem parity_exact (hf : Both f) (s : J → ZMod m) :
    fee f Prod.fst (endpoint s) = stepFee f s + 3/2*log 2 := by
  refine le_antisymm (parity_fee hf s) ?_
  have hd := diagonal_fee hf.1.1 (Fin 2)
  rw [Fintype.card_fin,Nat.cast_ofNat] at hd
  rw [← hd,stepFee,← fee_mul hf.1.1 hf.1.2]
  let p (e : (ZMod m × J) × Fin 2) := (parityVertex (e.1.1,e.2),e.1.2)
  apply fee_le hf.1.1 hf.1.2 _ _ _ _ p
  · exact fun a b he => parity_bijective.1 he
  have h (e : (ZMod m × J) × Fin 2) :
      endpoint s (p e) = parityVertex (Prod.map (stepEnd s) id e) :=
    (parity_add e.1.1 (s e.1.2) e.2).symm
  exact fun a b he => parity_bijective.1 ((h a).symm.trans (he.trans (h b)))

theorem combined_exact (hf : Both f) (hc : m.Coprime n) (s : J → ZMod m) (t : K → ZMod n) :
    stepFee f (combined s t) = stepFee f s + stepFee f t := by
  refine le_antisymm (combined_fee hf hc s t) ?_
  rw [stepFee,stepFee,stepFee,← fee_mul hf.1.1 hf.1.2]
  let p (e : (ZMod m × J) × (ZMod n × K)) := (combineMod (e.1.1,e.2.1),(e.1.2,e.2.2))
  apply fee_le hf.1.1 hf.1.2 _ _ _ _ p
  · exact fun a b he => combine_injective hc he
  have h (e : (ZMod m × J) × (ZMod n × K)) :
      stepEnd (combined s t) (p e) = combineMod (Prod.map (stepEnd s) (stepEnd t) e) :=
    (combine_add hc (e.1.1,e.2.1) (s e.1.2,t e.2.2)).symm
  exact fun a b he => combine_injective hc ((h a).symm.trans (he.trans (h b)))

theorem discrepancy_sum (hf : System f) (hc : m.Coprime n) (s : J → ZMod m) (t : K → ZMod n) :
    discrepancy f (combined s t) = discrepancy f s + discrepancy f t := by
  have hs : 0 < f (listTensor (orbitList s)) := phase_positive hf.1.1 s id
  have ht : 0 < f (listTensor (orbitList t)) := phase_positive hf.1.1 t id
  unfold discrepancy bits
  rw [combined_list hf.1.1 hf.1.2.1 hc,logb_mul hs.ne' ht.ne',Nat.cast_mul,
    log_mul (Nat.cast_ne_zero.mpr (NeZero.ne _)) (Nat.cast_ne_zero.mpr (NeZero.ne _)),
    combined_exact hf.2 hc]
  ring

def listDifference (f : Evaluation) (m : ℕ) :=
  if h : m = 0 then 0 else
    let _ : NeZero m := ⟨h⟩
    bits (f (listTensor (orbitList (bitStep m)))) - logb 2 m - 1/2 -
      cycleGain (middle f) m / log 2

theorem bit_discrepancy (f : Evaluation) (m : ℕ) [NeZero m] :
    discrepancy f (bitStep m) = log 2 * listDifference f m := by
  have hl : 0 < log 2 := log_pos (by norm_num)
  rw [listDifference,dite_eq_right (NeZero.ne m),cycleGain,cycleFee_eq,discrepancy,stepFee,logb]
  field_simp
  ring

theorem many_cycles {I : Type} (hf : System f) (S : Finset I) (u : I → ℕ)
    (hu : ∀ i ∈ S, 2 ≤ u i) (hc : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (u i).Coprime (u j)) :
    ∑ i ∈ S, listDifference f (u i) ≤ 3/2 := by
  rcases S.eq_empty_or_nonempty with h|h
  · norm_num [h]
  suffices hi : ∃ v : ℕ, ∃ _ : NeZero v, v = ∏ i ∈ S, u i ∧
      ∃ Y : Type, ∃ _ : Fintype Y, ∃ _ : Nonempty Y, ∃ s : Y → ZMod v,
        discrepancy f s = log 2 * ∑ i ∈ S, listDifference f (u i) by
    obtain ⟨v,_,_,Y,_,_,s,hs⟩ := hi
    apply le_of_mul_le_mul_left _ (log_pos (by norm_num : (1:ℝ)<2))
    rw [← hs,mul_comm (log 2)]
    exact discrepancy_le hf s
  induction S using Finset.induction_on with
  | empty => simp at h
  | @insert a S ha ih =>
    have ha' := hu a (mem_insert_self a S)
    have hd : NeZero (u a) := ⟨by omega⟩
    rcases S.eq_empty_or_nonempty with hs|hs
    · subst S
      refine ⟨u a,hd,by simp,Bool,inferInstance,inferInstance,bitStep (u a),?_⟩
      simpa using bit_discrepancy f (u a)
    have hm (i) (hi : i ∈ S) := hu i (mem_insert_of_mem hi)
    have hh (i) (hi : i ∈ S) (j) (hj : j ∈ S) :=
      hc i (mem_insert_of_mem hi) j (mem_insert_of_mem hj)
    obtain ⟨v,hv,hp,Y,_,_,s,hg⟩ := ih hm hh hs
    have hk : (u a).Coprime v := by
      rw [hp,Nat.coprime_prod_right_iff]
      exact fun i hi => hc a (mem_insert_self a S) i (mem_insert_of_mem hi)
        (fun e => ha (e ▸ hi))
    refine ⟨u a * v,inferInstance,by rw [prod_insert ha,hp],Bool × Y,
      inferInstance,inferInstance,combined (bitStep (u a)) s,?_⟩
    rw [sum_insert ha,mul_add,discrepancy_sum hf hk,hg,bit_discrepancy]

theorem gray_bijection (k : ℕ) (hk : 0 < k) :
    ∃ I : Type, ∃ _ : Fintype I, Fintype.card I = k ∧ ∃ w : ZMod (2^k) ≃ (I → Bool),
      ∀ x, oneChange (w x) (w (x+1)) := by
  obtain ⟨I,_,hi,w,hw,hc⟩ := cyclic_code k hk
  have hb := (Fintype.bijective_iff_injective_and_card w).mpr
    ⟨hw,by simp [ZMod.card,hi]⟩
  exact ⟨I,inferInstance,hi,Equiv.ofBijective w hb,hc⟩

end ATG.Graphs
