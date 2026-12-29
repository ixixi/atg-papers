module

public import ATG.Graphs.Arc

/-! The Fourier comparison pays the extra parity bit once, independent of the number of shifts. -/

@[expose] public section
noncomputable section
namespace ATG.Graphs

open ATG.A ATG.Types Filter Topology Real Finset Equiv
open scoped Classical

variable {m : ℕ} [NeZero m] {J : Type} [Fintype J] [DecidableEq J] [Nonempty J]
  {f : Evaluation}

def parityVertex (x : ZMod m × Fin 2) : ZMod (2*m) :=
  ↑(2*x.1.val + x.2.val)

theorem parity_bijective : Function.Bijective (parityVertex (m:=m)) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,by simp [ZMod.card,mul_comm]⟩
  rintro ⟨x,u⟩ ⟨y,v⟩ h
  have hx := x.val_lt
  have hy := y.val_lt
  have hh := (cast_under (N:=2*m) (a:=2*x.val+u.val) (b:=2*y.val+v.val)
    (by omega) (by omega)).mp h
  exact Prod.ext (ZMod.val_injective _ (by dsimp; omega)) (Fin.ext (by dsimp; omega))

theorem parity_add (x y : ZMod m) (a : Fin 2) :
    parityVertex (x+y,a) = parityVertex (x,a) + 2 * (y.val : ZMod (2*m)) := by
  have he (u : ℕ) : (↑(2*(u%m)) : ZMod (2*m)) = ↑(2*u) := by
    rw [ZMod.natCast_eq_natCast_iff',Nat.mul_mod_mul_left,Nat.mul_mod_mul_left,Nat.mod_mod]
  have h := he (x.val+y.val)
  rw [← ZMod.val_natCast (n:=m),Nat.cast_add,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val] at h
  simp only [parityVertex,Nat.cast_add,h]
  push_cast
  ring

omit [DecidableEq J] in
theorem parity_fee (hf : Both f) (s : J → ZMod m) :
    fee f Prod.fst (endpoint s) ≤ stepFee f s + 3/2*log 2 := by
  have hd := diagonal_fee hf.1.1 (Fin 2)
  rw [Fintype.card_fin,Nat.cast_ofNat] at hd
  rw [← hd,stepFee,← fee_mul hf.1.1 hf.1.2]
  let v := Equiv.ofBijective (parityVertex (m:=m)) parity_bijective
  let p := fun e : ZMod (2*m) × J => (((v.symm e.1).1,e.2),(v.symm e.1).2)
  apply fee_le hf.1.1 hf.1.2 _ _ _ _ p
  · exact fun a b he => v.symm.injective he
  have hh (e : ZMod (2*m) × J) :
      parityVertex (Prod.map (stepEnd s) id (p e)) = endpoint s e := by
    change parityVertex ((v.symm e.1).1 + s e.2,(v.symm e.1).2) = _
    rw [parity_add]
    exact congrArg (· + stepSize s e.2) (v.apply_symm_apply e.1)
  intro a b he
  rw [← hh,← hh,he]

def discrepancy (f : Evaluation) (s : J → ZMod m) :=
  log 2 * bits (f (listTensor (orbitList s))) + log m/2 - stepFee (middle f) s

theorem discrepancy_le (hf : System f) (s : J → ZMod m) :
    discrepancy f s ≤ 3/2 * log 2 := by
  have h := mul_le_mul_of_nonneg_left (circulant_bound hf.1.1 hf.1.2.1 s)
    (log_pos (by norm_num : (1:ℝ)<2)).le
  have he : circulant s = fun i j e => edges Prod.fst (endpoint s) i e j := by
    funext i j e
    simp [circulant,edges,endpoint,stepSize]
  rw [he] at h
  have ht := charge_middle f Prod.fst (endpoint s)
  unfold charge at ht
  rw [ht,mul_add,logb,← mul_div_assoc,mul_div_cancel₀ _ (log_pos (by norm_num : (1:ℝ)<2)).ne'] at h
  unfold discrepancy
  linarith only [h,parity_fee hf.2 s]

end ATG.Graphs
