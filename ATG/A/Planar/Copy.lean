module

public import ATG.A.Planar.Slicing

/-! Copying a shared label to a new point. Existing labels at other
sites are carried through the maps without being grouped together. -/

@[expose] public section
noncomputable section
namespace ATG.A.Network

open Shape Finset

variable {I : Type} [Fintype I] {s : Shape I} {a b : Point} {q : ℕ}

def tagged {D : Type} [DecidableEq D] (X : I → ℂ) (h : I → D) : I × D → ℂ :=
  fun z => if z.2 = h z.1 then X z.1 else 0

abbrev Stage (I : Type) (q : ℕ) := (I × Fin q) × Fin q × Fin q

def stageArray (X : I → ℂ) (h : I → Fin q) : Stage I q → ℂ :=
  fun z => if z.1.2.val + z.2.1.val = (h z.1.1).val + z.2.2.val then X z.1.1 else 0

theorem stage_cost (H : NetworkValue) (c : Point) (hq : 0 < q)
    (X : I → ℂ) {h : I → Fin q} (ha : Reads s a h) (b : Point) :
    H.val ((s ⊠ₛ leg c) ⊠ₛ leg a ⊠ₛ leg b) (stageArray X h) ≤
      H.val s X * ((4:ℝ) * q) ^ semi a b c := by
  classical
  have : NeZero (4*q) := ⟨by omega⟩
  obtain ⟨w, hw⟩ := interpolate_weight (show 2*q < 4*q by omega)
  have hh : (4:ℝ) * q = Fintype.card (Fin (4*q)) := by simp
  rw [hh]
  refine H.coherent a b c X _
    (fun y x => delta y.1.1 x)
    (fun y _ t => w t * (t.val:ℂ)^(q - (h y.1.1).val + y.2.1.val))
    (fun y _ t => (t.val:ℂ)^(q - y.2.2.val))
    (fun y _ t => (t.val:ℂ)^(y.1.2.val)) ?_ ?_ ?_ ?_ ?_
  · exact (local_delta s).pre (s' := s) (t' := ((s ⊠ₛ leg c) ⊠ₛ leg a ⊠ₛ leg b : Shape (Stage I q))) id (fun y => y.1.1) (fun _ _ _ h => h) (fun _ _ _ h => h.1.1)
  · intro y y' x x' hy _
    rw [ha _ _ hy.1.1, hy.2.1 rfl]
  · intro y y' x x' hy _
    rw [hy.2.2 rfl]
  · intro y y' x x' hy _
    rw [hy.1.2 rfl]
  · rintro ⟨⟨x,g⟩,v,z⟩
    have hh (t : Fin (4*q)) :
        w t * (t.val:ℂ)^(q - (h x).val + v.val) * (t.val:ℂ)^(q-z.val) * (t.val:ℂ)^g.val =
          w t * (t.val:ℂ)^(q - (h x).val + v.val + (q-z.val) + g.val) := by
      simp [mul_assoc, pow_add]
    have hb : q - (h x).val + v.val + (q-z.val) + g.val < 4*q := by omega
    simp [stageArray, delta, ite_mul, hh, hw _ hb]
    split <;> split <;> first | rfl | omega

theorem copy_once (H : NetworkValue) (c : Point) (hq : 0 < q)
    (X : I → ℂ) {h l : I → Fin q} (ha : Reads s a h) (hb : Reads s b l)
    (hl : ∀ x, X x ≠ 0 → h x = l x) :
    H.val (s ⊠ₛ leg c) (tagged X h) * (q:ℝ) ^ length a b ≤
      H.val s X * ((4:ℝ) * q) ^ semi a b c := by
  have : NeZero q := ⟨by omega⟩
  let t := (s ⊠ₛ (leg c : Shape (Fin q))) ⊠ₛ
    (leg a : Shape (Fin q)) ⊠ₛ (leg b : Shape (Fin q))
  let A := fun y : Stage I q => q^2 - (h y.1.1).val^2 + 2*(h y.1.1).val*y.2.1.val
  let B := fun y : Stage I q => 2*(q^2 - (l y.1.1).val*y.2.2.val)
  let C := fun y : Stage I q => y.1.2.val^2
  have hA : Reads t a A := fun _ _ hx => by unfold A; rw [ha _ _ hx.1.1, hx.2.1 rfl]
  have hB : Reads t b B := fun _ _ hx => by unfold B; rw [hb _ _ hx.1.1, hx.2.2 rfl]
  have hC : Reads t c C := fun _ _ hx => by unfold C; rw [hx.1.2 rfl]
  have hg : H.val t (grade A B C (3*q^2) (stageArray X h)) ≤ H.val t (stageArray X h) := by
    apply minimal_grade H hA hB hC
    rintro ⟨⟨x,g⟩,v,z⟩ hx
    simp only [stageArray] at hx
    split at hx
    · rename_i he
      change _ ≤ q^2 - (h x).val^2 + 2*(h x).val*v.val + 2*(q^2 - (l x).val*z.val) + g.val^2
      rw [← hl _ hx]
      exact (square_filter _ _ _ _ he).1
    contradiction
  have he : grade A B C (3*q^2) (stageArray X h) =
      pairArray (tagged X h) (wireArray (Fin q)) := by
    funext ⟨⟨x,g⟩,v,z⟩
    by_cases hx : X x = 0
    · simp [grade, stageArray, pairArray, tagged, hx]
    by_cases he : g.val + v.val = (h x).val + z.val
    · have hh := (square_filter _ _ _ _ he).2
      simp [grade,A,B,C,pairArray,stageArray,tagged,wireArray,delta,← hl _ hx,he,hh]
      grind
    have hh : ¬(g = h x ∧ v = z) := by rintro ⟨rfl,rfl⟩; exact he rfl
    simp [grade,A,B,C,pairArray,stageArray,tagged,wireArray,delta,he]
    grind
  unfold t at hg
  rw [he, H.product, H.wire, Fintype.card_fin] at hg
  exact hg.trans (stage_cost H c hq X ha b)

variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]

omit [Nonempty D] in
theorem tagged_power (H : NetworkValue) (s : Shape I) (c : Point) (n : ℕ)
    (e : (Fin n → D) ≃ Fin q) (X : I → ℂ) (h : I → D) :
    H.val (copies n s ⊠ₛ leg c) (tagged (powerArray n X) (fun x => e (h ∘ x))) =
      H.val (s ⊠ₛ leg c) (tagged X h)^n := by
  rw [← H.power]
  let d := (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => I) (fun _ => D)).trans
    (Equiv.prodCongr (Equiv.refl _) e)
  refine H.relabel _ _ _ _ d.symm ?_ ?_
  · rintro p ⟨x,g⟩ ⟨y,j⟩
    change ((∀ i, Agree p s (x i) (y i)) ∧ (p = c → g = j)) ↔
      ∀ i, Agree p s (x i) (y i) ∧ (p = c → e.symm g i = e.symm j i)
    constructor
    · exact fun ⟨hx,hg⟩ i => ⟨hx i, fun hp => by rw [hg hp]⟩
    · exact fun h => ⟨fun i => (h i).1, fun hp => e.symm.injective (funext fun i => (h i).2 hp)⟩
  · rintro ⟨x,g⟩
    by_cases hg : g = e (h ∘ x)
    · subst g
      simp [tagged,powerArray,d]
    have hh : ∃ i, e.symm g i ≠ h (x i) := by
      by_contra! hh
      exact hg (e.symm_apply_eq.mp (funext hh))
    obtain ⟨i,hi⟩ := hh
    rw [tagged, ite_eq_right hg, powerArray]
    exact (prod_eq_zero (mem_univ i) (by simp [tagged,d,hi])).symm

theorem copy (H : NetworkValue) (c : Point) (X : I → ℂ)
    {h l : I → D} (ha : Reads s a h) (hb : Reads s b l)
    (hl : ∀ x, X x ≠ 0 → h x = l x) :
    H.val (s ⊠ₛ leg c) (tagged X h) * (Fintype.card D : ℝ) ^ length a b ≤
      H.val s X * (Fintype.card D : ℝ) ^ semi a b c := by
  let m := Fintype.card D
  have hm : 0 < m := Fintype.card_pos
  apply subexponential (c := 0) (d := (4:ℝ) ^ semi a b c)
    (mul_nonneg (H.nonneg _ _) (by positivity))
  intro n _
  let e : (Fin n → D) ≃ Fin (m^n) := Fintype.equivFinOfCardEq (by simp [m])
  have he := copy_once H c (pow_pos hm n) (powerArray n X)
    (h := fun x => e (h ∘ x)) (l := fun x => e (l ∘ x))
    (s := copies n s) (a := a) (b := b)
    (fun _ _ hx => congrArg e (funext fun i => ha _ _ (hx i)))
    (fun _ _ hx => congrArg e (funext fun i => hb _ _ (hx i)))
    (fun _ hx => congrArg e (funext fun i => hl _ (prod_ne_zero_iff.mp hx i (mem_univ i))))
  rw [tagged_power, H.power, Nat.cast_pow, Real.mul_rpow (by norm_num) (by positivity)] at he
  have hp (w : ℝ) : ((m:ℝ)^n)^w = ((m:ℝ)^w)^n := by
    rw [← Real.rpow_natCast_mul (by positivity), mul_comm, Real.rpow_mul_natCast (by positivity)]
  rw [hp,hp] at he
  rw [mul_zero,zero_add,mul_pow,mul_pow]
  exact he.trans_eq (by unfold m; ring)

theorem copy_shift (H : NetworkValue) (c : Point) (X : I → ℂ)
    {h l : I → D} (ha : Reads s a h) (hb : Reads s b l)
    (hl : ∀ x, X x ≠ 0 → h x = l x) :
    H.val (s ⊠ₛ leg c) (tagged X h) ≤
      H.val s X * (Fintype.card D : ℝ) ^ (semi a b c - length a b) := by
  rw [Real.rpow_sub (by positivity), ← mul_div_assoc, le_div_iff₀ (by positivity)]
  exact copy H c X ha hb hl

end ATG.A.Network
