module

public import ATG.Graphs.BitMix

/-! Using the sum of the erasure probabilities, without regularity assumptions on the individual bits. -/

@[expose] public section
noncomputable section
namespace ATG.Graphs

open ATG.A ATG.Types Filter Topology Real Finset Equiv
open scoped Classical

variable {A I : Type} [Fintype A] [Fintype I] [Nonempty A] {f : Evaluation}

theorem mask_sum (u : I → A × Bool → Bool) (hu : ∀ a, ∃! i, u i (a,false) ≠ u i (a,true))
    (p : Option Bool × Bool) :
    ∑ i, symJoint (u i) p =
      maskJoint True p + ((Fintype.card I:ℝ)-1) * maskJoint False p := by
  simp_rw [sym_value]
  rw [sum_comm]
  have hh (a : A) : ∑ i, maskJoint (u i (a,false) ≠ u i (a,true)) p =
      maskJoint True p + ((Fintype.card I:ℝ)-1) * maskJoint False p := by
    obtain ⟨i,hi,he⟩ := hu a
    rw [← add_sum_erase _ _ (mem_univ i)]
    have hx (j) (hj : j ∈ univ.erase i) : maskJoint (u j (a,false) ≠ u j (a,true)) p = maskJoint False p :=
      congrArg (fun b => maskJoint b p) (eq_false (fun h => (mem_erase.mp hj).1 (he j h)))
    have hk : 1 ≤ Fintype.card I := Fintype.card_pos_iff.mpr ⟨i⟩
    rw [sum_congr rfl hx,sum_const,card_erase_of_mem (mem_univ i),card_univ,
      nsmul_eq_mul,Nat.cast_sub hk,Nat.cast_one]
    simp [hi]
  simp only [← mul_sum,hh,← sum_mul,flat_law.2,one_mul]

theorem erase_match [Nonempty I] {J : Type} [Fintype J]
    (hf : LocalRules f) (hm : Multiplicative f) (hk : 2 ≤ Fintype.card I)
    (u : I → A × Bool → Bool) (hu : ∀ a, ∃! i, u i (a,false) ≠ u i (a,true))
    (v : A × Bool → J) (hv : ∀ a b, v a = v b ↔ ∀ i, u i a = u i b)
    (hn : 0 ≤ gain f Prod.fst Prod.snd (maskJoint True)) :
    gain f Prod.fst v (flat (A × Bool)) ≤
      2*((Fintype.card I:ℝ)-1) * gain f Prod.fst Prod.snd halfLaw := by
  let k : ℝ := Fintype.card I
  let d := 2*(k-1)
  have hk' : 2 ≤ k := by unfold k; exact_mod_cast hk
  have hd : 0 < d := by unfold d; linarith
  let w : Option I → ℝ := fun o => o.elim ((k-2)/d) (fun _ => 1/d)
  let q : Option I → Option Bool × Bool → ℝ := fun o => o.elim (maskJoint True) (fun i => symJoint (u i))
  have hw : w ∈ laws (Option I) := by
    constructor
    · rintro (_|i)
      · exact div_nonneg (by linarith : 0 ≤ k-2) hd.le
      exact (by positivity : 0 ≤ (1:ℝ)/d)
    simp [w,Fintype.sum_option,nsmul_eq_mul,← show k = (Fintype.card I:ℝ) from rfl]
    field_simp
    unfold d
    ring
  have hq : ∀ o, q o ∈ channelLaws Prod.fst Prod.snd posterior := by
    rintro (_|i)
    · exact mask_erased
    exact sym_channel _
  have he : ∑ o, w o • q o = halfLaw := by
    funext p
    simp only [Finset.sum_apply,w,q,Fintype.sum_option,Option.elim,Pi.smul_apply,
      smul_eq_mul,← mul_sum,mask_sum u hu,mask_half,← show k = (Fintype.card I:ℝ) from rfl]
    field_simp
    unfold d
    ring
  have ht := disclosure hf hm hw hq
  rw [he] at ht
  simp only [w,q,Fintype.sum_option,Option.elim,← mul_sum] at ht
  apply (one_match hf hm u hu v hv).trans
  apply (sum_le_sum (s:=univ) (fun i _ => sym_gain hf hm (u i))).trans
  have hl := mul_nonneg (div_nonneg (by linarith : 0 ≤ k-2) hd.le) hn
  have hv' := (le_add_of_nonneg_left hl).trans ht
  rw [one_div,inv_mul_le_iff₀ hd] at hv'
  exact hv'

end ATG.Graphs
