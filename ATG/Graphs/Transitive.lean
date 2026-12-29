module

public import ATG.Graphs.Radix

/-! Transitivity for the chosen cyclic graph. The two sides of the graph
are preserved throughout. -/

@[expose] public section
noncomputable section
namespace ATG.Graphs

open ATG.A Finset

variable {E I J K : Type} {m n q : ℕ}

def MapsEdge (l : E → I) (r : E → K) (e e' : E) : Prop :=
  ∃ (p : Equiv.Perm I) (u : Equiv.Perm K) (w : Equiv.Perm E),
    w e = e' ∧ (∀ a, l (w a) = p (l a)) ∧ ∀ a, r (w a) = u (r a)

theorem MapsEdge.refl (l : E → I) (r : E → K) (e : E) : MapsEdge l r e e :=
  ⟨Equiv.refl _, Equiv.refl _, Equiv.refl _,rfl,fun _ => rfl,fun _ => rfl⟩

theorem MapsEdge.trans {l : E → I} {r : E → K} {e t e' : E}
    (h : MapsEdge l r e t) (g : MapsEdge l r t e') : MapsEdge l r e e' := by
  obtain ⟨p,u,w,rfl,hl,hr⟩ := h
  obtain ⟨p',u',w',rfl,hl',hr'⟩ := g
  exact ⟨p.trans p', u.trans u', w.trans w',rfl,
    fun a => (hl' _).trans (congrArg p' (hl a)), fun a => (hr' _).trans (congrArg u' (hr a))⟩

theorem MapsEdge.symm {l : E → I} {r : E → K} {e e' : E}
    (h : MapsEdge l r e e') : MapsEdge l r e' e := by
  obtain ⟨p,u,w,rfl,hl,hr⟩ := h
  refine ⟨p.symm,u.symm,w.symm, w.symm_apply_apply _,fun a => ?_,fun a => ?_⟩
  · rw [Equiv.eq_symm_apply, ← hl, w.apply_symm_apply]
  rw [Equiv.eq_symm_apply, ← hr, w.apply_symm_apply]

variable [NeZero m]

def stepSize (s : J → ZMod m) (j : J) : ZMod (2*m) := 2 * ((s j).val : ZMod (2*m))

def endpoint (s : J → ZMod m) (e : ZMod (2*m) × J) := e.1 + stepSize s e.2

theorem stepSize_injective (s : J → ZMod m) (hs : Function.Injective s) :
    Function.Injective (stepSize s) := by
  intro i j h
  have h' : (↑(2*(s i).val) : ZMod (2*m)) = ↑(2*(s j).val) := by
    simpa [stepSize] using h
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by have := (s i).val_lt; omega),
    Nat.mod_eq_of_lt (by have := (s j).val_lt; omega)] at h'
  exact hs (ZMod.val_injective m (by omega))

theorem simple_circulant (s : J → ZMod m) (hs : Function.Injective s) :
    Function.Injective (fun e : ZMod (2*m) × J => (e.1, endpoint s e)) := by
  rintro ⟨x,i⟩ ⟨y,j⟩ he
  simp only [Prod.mk.injEq, endpoint] at he
  obtain ⟨rfl,he⟩ := he
  exact Prod.ext rfl (stepSize_injective s hs (add_left_cancel he))

omit [NeZero m] in
theorem translate_edge (s : J → ZMod m) (x : ZMod (2*m)) (i : J) :
    MapsEdge Prod.fst (endpoint s) (0,i) (x,i) := by
  refine ⟨Equiv.addLeft x, Equiv.addLeft x,
    Equiv.prodCongr (Equiv.addLeft x) (Equiv.refl J), by simp,fun _ => rfl,?_⟩
  intro a
  simp [endpoint, add_assoc]

omit [NeZero m] in
theorem stepSize_radix {b : ℕ} (r : J ≃ Fin q) (i : J) :
    stepSize (shifts m b r) i = 2 * (b : ZMod (2*m)) ^ (r i).val := by
  have he (a : ℕ) : (↑(2*(a%m)) : ZMod (2*m)) = ↑(2*a) := by
    rw [ZMod.natCast_eq_natCast_iff', Nat.mul_mod_mul_left,
      Nat.mul_mod_mul_left, Nat.mod_mod]
  have h := he (b^(r i).val)
  rw [stepSize, shifts, ← Nat.cast_pow, ZMod.val_natCast]
  push_cast at h
  exact h

omit [NeZero m] in
theorem base_unit (hn : 0 < n) (hq : 0 < q) (hm : m = (2*n+1)^q - 1) :
    IsUnit (↑(2*n+1) : ZMod (2*m)) := by
  rw [ZMod.isUnit_iff_coprime,Nat.coprime_mul_iff_right, Nat.coprime_two_right, hm,
    ← Nat.coprime_pow_left_iff hq, Nat.coprime_self_sub_right (Nat.succ_le_of_lt (by positivity))]
  exact ⟨⟨n,rfl⟩,Nat.coprime_one_right _⟩

omit [NeZero m] in
theorem rotate_edge (hn : 0 < n) (hm : m = (2*n+1)^(q+1)-1)
    (r : J ≃ Fin (q+1)) (i : Fin (q+1)) :
    MapsEdge Prod.fst (endpoint (shifts m (2*n+1) r)) (0,r.symm i) (0,r.symm (i+1)) := by
  let b := 2*n+1
  let a : ZMod (2*m) := b
  have hu : IsUnit a := base_unit hn (Nat.succ_pos _) hm
  let p := Units.mulLeft hu.unit
  have hp (x) : p x = a*x := rfl
  let v := (r.trans (Equiv.addRight 1)).trans r.symm
  refine ⟨p,p,Equiv.prodCongr p v, ?_,fun _ => rfl,?_⟩
  · simp [v,hp]
  rintro ⟨x,j⟩
  have hq : 2 * a^(q+1) = 2 := by
    have he : b^(q+1) = m+1 := by
      have : 1 ≤ b^(q+1) := by unfold b; exact Nat.succ_le_of_lt (by positivity)
      change m = b^(q+1)-1 at hm
      omega
    have hz : (↑(2*m) : ZMod (2*m)) = 0 := ZMod.natCast_self _
    rw [Nat.cast_mul, Nat.cast_ofNat] at hz
    change 2 * (b : ZMod (2*m))^(q+1) = 2
    rw [← Nat.cast_pow, he, Nat.cast_add, Nat.cast_one, mul_add,hz,zero_add,mul_one]
  simp only [endpoint, Equiv.prodCongr_apply, hp, stepSize_radix, mul_add,
    Prod.map_apply, v, Equiv.trans_apply, r.apply_symm_apply]
  change a*x + 2 * a^((r j)+1).val = a*x + a*(2*a^(r j).val)
  rw [Fin.val_add_one]
  split
  · next h => rw [h, Fin.val_last, pow_zero, mul_one, show a*(2*a^q) = 2*a^(q+1) by ring, hq]
  ring

omit [NeZero m] in
theorem edge_transitive (hn : 0 < n) (hq : 0 < q) (hm : m = (2*n+1)^q - 1)
    (r : J ≃ Fin q) (e e' : ZMod (2*m) × J) :
    MapsEdge Prod.fst (endpoint (shifts m (2*n+1) r)) e e' := by
  cases q with
  | zero => omega
  | succ q =>
    let s := shifts m (2*n+1) r
    have h (i : Fin (q+1)) : MapsEdge Prod.fst (endpoint s)
        (0,r.symm 0) (0,r.symm i) := by
      induction i using Fin.induction with
      | zero => exact MapsEdge.refl _ _ _
      | succ j ih =>
        have e : j.castSucc + 1 = j.succ := by
          apply Fin.ext
          rw [Fin.val_add_one, ite_eq_right (Fin.castSucc_ne_last j)]
          rfl
        rw [← e]
        exact ih.trans (rotate_edge hn hm r _)
    have h' (a : ZMod (2*m) × J) : MapsEdge Prod.fst (endpoint s) (0,r.symm 0) a :=
      (show MapsEdge Prod.fst (endpoint s) (0,r.symm 0) (0,a.2) by
        simpa using h (r a.2)).trans (translate_edge _ _ _)
    exact (h' e).symm.trans (h' e')

end ATG.Graphs
