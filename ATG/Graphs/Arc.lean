module

public import ATG.Graphs.Even

/-! Opening a cycle at one edge and packing disjoint copies in longer cycles. -/

@[expose] public section
noncomputable section
namespace ATG.Graphs

open ATG.A ATG.Types Filter Topology Real Finset Equiv
open scoped Classical

variable {m N q : ℕ} [NeZero m] [NeZero N] {f : Evaluation}

abbrev Arc (m : ℕ) := Fin m ⊕ Fin (m-1)

def arcL (m : ℕ) : Arc m → ℕ := Sum.elim Fin.val Fin.val
def arcR (m : ℕ) : Arc m → ℕ := Sum.elim Fin.val (fun i => i.val+1)
def arcBit (m : ℕ) : Arc m → Bool := Sum.elim (fun _ => false) (fun _ => true)
def arcMap (m N : ℕ) (i : Arc m) : ZMod N × Bool := (↑(arcL m i), arcBit m i)

omit [NeZero m] in
theorem arc_left (i : Arc m) : arcL m i < m := by
  cases i <;> simp [arcL]
  omega

omit [NeZero m] in
theorem arc_right (i : Arc m) : arcR m i < m := by
  cases i <;> simp [arcR]
  omega

omit [NeZero m] [NeZero N] in
theorem arc_step (i : Arc m) : stepEnd (bitStep N) (arcMap m N i) = ↑(arcR m i) := by
  cases i <;> simp [arcL,arcR,arcMap,stepEnd,bitStep,arcBit]

omit [NeZero N] in
theorem cast_under {a b : ℕ} (ha : a < N) (hb : b < N) :
    (a : ZMod N) = b ↔ a = b := by
  rw [ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb]

omit [NeZero m] [NeZero N] in
theorem arc_simple (h : m ≤ N) : Function.Injective (arcMap m N) := by
  intro i j hij
  have h₁ := (cast_under ((arc_left i).trans_le h) ((arc_left j).trans_le h)).mp
    (congrArg Prod.fst hij)
  have h₂ : arcBit m i = arcBit m j := congrArg Prod.snd hij
  cases i <;> cases j <;> simp [arcL,arcBit] at h₁ h₂ ⊢ <;> exact Fin.ext h₁

theorem arc_slice (hf : Both f) (hm : 2 ≤ m) (h : m ≤ N) :
    cycleFee f N ≤ fee f (fun i : Arc m => (arcL m i : ZMod m)) (fun i => (arcR m i : ZMod m)) +
      3/2*(log ((N:ℝ)*2) - log ((m:ℝ)*2-1)) := by
  have ht := slice_edges hf.1.1 hf.1.2 (cycle_simple (hm.trans h)) cycle_moves (arc_simple h)
  have hl (i j : Arc m) : (Prod.fst ∘ arcMap m N) i = (Prod.fst ∘ arcMap m N) j ↔
      (arcL m i : ZMod m) = arcL m j :=
        (cast_under ((arc_left i).trans_le h) ((arc_left j).trans_le h)).trans
        (cast_under (arc_left i) (arc_left j)).symm
  have hr (i j : Arc m) : (stepEnd (bitStep N) ∘ arcMap m N) i =
      (stepEnd (bitStep N) ∘ arcMap m N) j ↔ (arcR m i : ZMod m) = arcR m j := by
    rw [Function.comp_apply,Function.comp_apply,arc_step,arc_step]
    exact (cast_under ((arc_right i).trans_le h) ((arc_right j).trans_le h)).trans
      (cast_under (arc_right i) (arc_right j)).symm
  have hc : Fintype.card (Arc m) = m*2-1 := by
    simp [Arc]
    omega
  rw [fee_congr hf.1.1.1 hl hr,hc,Fintype.card_prod,ZMod.card,Fintype.card_bool,
    Nat.cast_sub (by omega),Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] at ht
  rw [cycleFee_eq]
  exact ht

omit [NeZero m] [NeZero N] in
theorem block_decode (h : q*m ≤ N) {i j : Fin q} {a b : ℕ} (ha : a<m) (hb : b<m)
    (he : (↑(i.val*m+a) : ZMod N) = ↑(j.val*m+b)) : i=j ∧ a=b := by
  have hbnd (k : Fin q) (u : ℕ) (hu : u<m) : k.val*m+u < N :=
    (Nat.add_lt_add_left hu _).trans_le (by rw [← Nat.succ_mul]; exact (Nat.mul_le_mul_right m k.isLt).trans h)
  have hh := (cast_under (hbnd i _ ha) (hbnd j _ hb)).mp he
  have hm := congrArg (· % m) hh
  rw [Nat.mul_comm _ m,Nat.mul_comm j.val m,Nat.mul_add_mod,Nat.mul_add_mod,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] at hm
  subst b
  exact ⟨Fin.ext (Nat.eq_of_mul_eq_mul_right (by omega : 0<m) (Nat.add_right_cancel hh)),rfl⟩

theorem arc_pack [NeZero q] (hf : Both f) (h : q*m ≤ N) :
    fee f (fun i : Arc m => (arcL m i : ZMod m)) (fun i => (arcR m i : ZMod m)) + 3/2*log q ≤ cycleFee f N := by
  let a := fun z : Arc m × Fin q => (↑(z.2.val*m+arcL m z.1) : ZMod N)
  let p := fun z : Arc m × Fin q => (a z,arcBit m z.1)
  have he (z : Arc m × Fin q) : stepEnd (bitStep N) (p z) = ↑(z.2.val*m+arcR m z.1) := by
    rcases z with ⟨i|i,k⟩ <;> simp [p,a,stepEnd,arcBit,arcL,arcR,bitStep,add_assoc]
  have hd := diagonal_fee hf.1.1 (Fin q)
  rw [Fintype.card_fin] at hd
  rw [cycleFee_eq,← hd,← fee_mul hf.1.1 hf.1.2]
  apply fee_le hf.1.1 hf.1.2 _ _ _ _ p
  · intro i j h'
    obtain ⟨ha,hb⟩ := block_decode (i:=i.2) (j:=j.2) h (arc_left i.1) (arc_left j.1) h'
    exact Prod.ext (congrArg Nat.cast hb) ha
  intro i j h'
  rw [he,he] at h'
  obtain ⟨ha,hb⟩ := block_decode (i:=i.2) (j:=j.2) h (arc_right i.1) (arc_right j.1) h'
  exact Prod.ext (congrArg Nat.cast hb) ha

end ATG.Graphs
