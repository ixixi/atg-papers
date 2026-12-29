module

public import ATG.Graphs.Orbit

/-! A single Fourier transform and a minimal weight slice separate a list
of characters from the edge tensor of a circulant bipartite graph. -/

@[expose] public section
noncomputable section
namespace ATG.Graphs

open ATG.A Finset Real

variable {m : ℕ} [NeZero m] {J : Type} [Fintype J] [DecidableEq J]

def circulant (s : J → ZMod m) :
    Triple (ZMod (2*m)) (ZMod (2*m)) (ZMod (2*m) × J) :=
  fun x y e => if x = e.1 ∧ y = e.1 + 2 * (s e.2).val then 1 else 0

abbrev Index (n : ℕ) := ZMod n × Fin n

def band (s : J → ZMod m) : Triple (Index m) (Index m) (J × Fin m) :=
  fun i j k => if i.2 = j.2 ∧ i.2.val + j.1.val = i.1.val + k.2.val then
    phase (j.1 * s k.1) else 0

omit [DecidableEq J] in
theorem local_circulant {I K L : Type} (s : J → ZMod m)
    (A : I → ZMod (2*m) × Fin m → ℂ)
    (B : K → ZMod (2*m) × Fin m → ℂ)
    (C : L → ZMod (2*m) × J → ℂ) (i : I) (j : K) (k : L) :
    localImage A B (fun k e => C k e.1) (grouped (circulant s) (wire (Fin m))) i j k =
      ∑ e : ZMod (2*m) × J, C k e * ∑ t, A i (e.1,t) * B j (e.1 + 2 * (s e.2).val,t) := by
  let X := grouped (circulant s) (wire (Fin m))
  have hx (e : ZMod (2*m) × J) :
      ∑ x, A i x * ∑ y, B j y * X x y (e,()) =
      ∑ t, A i (e.1,t) * B j (e.1 + 2 * (s e.2).val,t) := by
    simp [X, grouped, wire, delta, circulant, Fintype.sum_prod_type,
      ite_and, mul_ite]
  change ∑ x, A i x * ∑ y, B j y * ∑ e, C k e.1 * X x y e = _
  simp_rw [← hx, Fintype.sum_prod_type (α₁ := ZMod (2*m) × J) (α₂ := Unit)]
  simp only [Fintype.sum_unique, mul_sum]
  conv_lhs => arg 2; ext; rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  ring

theorem phase_band (s : ZMod m) (v w : ZMod m) (t z : Fin m) :
    (∑ x : ZMod (2*m), ((2*(m:ℂ))⁻¹ * phase (x * -(z.val : ZMod (2*m)))) *
      (phase (x * ((t.val : ZMod (2*m)) - (v.val : ZMod (2*m)))) *
        phase ((x + 2 * (s.val : ZMod (2*m))) * (w.val : ZMod (2*m))))) =
      if t.val + w.val = v.val + z.val then phase (w * s) else 0 := by
  let a : ZMod (2*m) := ↑(t.val+w.val) - ↑(v.val+z.val)
  have eq : a = 0 ↔ t.val + w.val = v.val + z.val := by
    rw [show a = _ from rfl, sub_eq_zero, ZMod.natCast_eq_natCast_iff',
      Nat.mod_eq_of_lt (show t.val+w.val < 2*m by have := w.val_lt; omega),
      Nat.mod_eq_of_lt (show v.val+z.val < 2*m by have := v.val_lt; omega)]
  have calc₁ (x : ZMod (2*m)) :
      phase (x * -(z.val : ZMod (2*m))) *
        (phase (x * ((t.val : ZMod (2*m)) - (v.val : ZMod (2*m)))) *
          phase ((x + 2 * (s.val : ZMod (2*m))) * (w.val : ZMod (2*m)))) =
      phase (x * a) * phase (2 * ((↑(w.val*s.val) : ZMod (2*m)))) := by
    rw [← phase_add, ← phase_add, ← phase_add]
    congr 1
    unfold a
    push_cast
    ring
  have hn : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  simp only [mul_assoc, calc₁, ← mul_sum, ← sum_mul, phase_sum, eq,
    phase_double]
  simp only [Nat.cast_mul, ZMod.natCast_zmod_val]
  split <;> simp [hn, ← mul_assoc]

theorem band_le {f : Evaluation} (hf : MonotoneLocal f) (s : J → ZMod m) :
    f (band s) ≤ f (grouped (circulant s) (wire (Fin m))) := by
  let A := fun i : Index m => fun x : ZMod (2*m) × Fin m =>
    if i.2 = x.2 then phase (x.1 * ((i.2.val : ZMod (2*m)) - (i.1.val : ZMod (2*m)))) else 0
  let B := fun i : Index m => fun x : ZMod (2*m) × Fin m =>
    if i.2 = x.2 then phase (x.1 * (i.1.val : ZMod (2*m))) else 0
  let C := fun i : J × Fin m => fun x : ZMod (2*m) × J =>
    if i.1 = x.2 then (2*(m:ℂ))⁻¹ * phase (x.1 * -(i.2.val : ZMod (2*m))) else 0
  have he : localImage A B (fun k e => C k e.1)
      (grouped (circulant s) (wire (Fin m))) = band s := by
    funext ⟨v,t⟩ ⟨w,u⟩ ⟨j,z⟩
    rw [local_circulant s A B C]
    by_cases h : t = u
    · subst u
      simpa [A,B,C, band, Fintype.sum_prod_type, ite_mul, mul_ite] using
        phase_band (s j) v w t z
    simp [A,B,C, band, ite_mul, mul_ite, h]
  rw [← he]
  exact hf _ _ _ _

/-- The weight of a surviving term is a constant plus (t-z)^2. -/
theorem spectrum_le {f : Evaluation} (hf : LocalRules f) (hp : Multiplicative f)
    (s : J → ZMod m) :
    f (listTensor (orbitList s)) * m ≤
      f (circulant s) * (m:ℝ) ^ (2/3:ℝ) := by
  let A := fun i : Index m => m^2 - i.2.val^2 + 2*i.2.val*i.1.val
  let B := fun i : Index m => 2*(m^2 - i.2.val*i.1.val)
  let C := fun i : J × Fin m => i.2.val^2
  let v := fun x : ZMod m => (⟨x.val,x.val_lt⟩ : Fin m)
  have hs := minimum_slice (by norm_num : (1:ℝ)/3 < 1) (original_weight.mpr ⟨hf,hp⟩)
    A B C (band s) (d := 3*m^2) (by
      rintro ⟨x,t⟩ ⟨y,u⟩ ⟨j,z⟩ h
      simp only [band, ne_eq] at h
      split at h
      · next e =>
          obtain ⟨rfl,e⟩ := e
          exact (square_filter t (v x) (v y) z (by simp [v]; omega)).1
      contradiction)
  have he : slice A B C (3*m^2) (band s) =
      grouped (listTensor (orbitList s)) (listTensor (1 : Matrix (Fin m) (Fin m) ℂ)) := by
    funext ⟨x,t⟩ ⟨y,u⟩ ⟨j,z⟩
    by_cases ht : t = u
    · subst u
      by_cases ha : t.val + y.val = x.val + z.val
      · have h₁ : A (x,t) + B (y,t) + C (j,z) = 3*m^2 ↔ z=t ∧ x=y := by
          have h := (square_filter t (v x) (v y) z (by simp [v]; omega)).2
          simpa only [v, Fin.mk.injEq, (ZMod.val_injective m).eq_iff] using h
        simp [slice, band, ha, h₁, grouped, listTensor, orbitList, Matrix.one_apply]
        grind
      by_cases hxy : x = y
      · subst y
        have htz : z ≠ t := by intro h; subst z; omega
        simp [slice,band,ha, grouped,listTensor,htz]
      simp [slice,band,ha, grouped,listTensor,hxy]
    simp [slice,band,ht, grouped,listTensor]
  rw [he] at hs
  have h := hs.trans (band_le hf.1 s)
  have dy : f (grouped (listTensor (orbitList s))
      (listTensor (1 : Matrix (Fin m) (Fin m) ℂ))) =
      f (listTensor (orbitList s)) * f (listTensor (1 : Matrix (Fin m) (Fin m) ℂ)) := hp _ _
  have dx : f (grouped (circulant s) (wire (Fin m))) =
      f (circulant s) * f (wire (Fin m)) := hp _ _
  have hd : f (listTensor (1 : Matrix (Fin m) (Fin m) ℂ)) = (Fintype.card (Fin m) : ℝ) :=
    triple_diagonal hf _
  have hw : f (wire (Fin m)) = (Fintype.card (Fin m) : ℝ) ^ (2/3:ℝ) := hf.2.2 _
  rwa [dy, dx, hd, hw, Fintype.card_fin] at h

theorem circulant_bound [Nonempty J] {f : Evaluation} (hf : LocalRules f)
    (hp : Multiplicative f) (s : J → ZMod m) :
    bits (f (listTensor (orbitList s))) + logb 2 m / 2 ≤ bits (f (circulant s)) := by
  have h := spectrum_le hf hp s
  have hm : (0:ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have ho : 0 < f (listTensor (orbitList s)) := phase_positive hf s id
  have hx : 0 < f (circulant s) :=
    pos_of_mul_pos_left ((mul_pos ho hm).trans_le h) (by positivity)
  have hh := logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by positivity) h
  rw [logb_mul ho.ne' hm.ne', logb_mul hx.ne' (by positivity),
      logb_rpow_eq_mul_logb_of_pos hm] at hh
  unfold bits
  linarith

end ATG.Graphs
