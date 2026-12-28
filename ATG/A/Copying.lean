module

public import ATG.A.Slices

/-! Direct proof of the two-reader case of the common-label construction
in Euclidean geometry in the asymptotic spectrum of tensors, Prop. 5.2.
Only local linear maps, block addition, products and wire values are used. -/

@[expose] public section
noncomputable section
namespace ATG.A
open Finset

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] {b : ℝ}
    {f : Evaluation} {q : ℕ}

def appendLabel (X : Triple I J K) (h : I → Fin q) : Triple I J (K × Fin q) :=
  fun i j k => if k.2 = h i then X i j k.1 else 0

theorem square_filter (h v w g : Fin q) (he : g.val + v.val = h.val + w.val) :
    3*q^2 ≤ (q^2 - h.val^2 + 2*h.val*v.val) + 2*(q^2 - h.val*w.val) + g.val^2 ∧
    ((q^2 - h.val^2 + 2*h.val*v.val) + 2*(q^2 - h.val*w.val) + g.val^2 = 3*q^2 ↔
      g = h ∧ v = w) := by
  have h₁ : h.val^2 ≤ q^2 := Nat.pow_le_pow_left h.isLt.le _
  have h₂ := Nat.mul_le_mul h.isLt.le w.isLt.le
  rw [← sq] at h₂
  have ho := congrArg (fun n : ℕ => 2 * h.val * n) he
  have hi := Nat.sub_add_cancel h₁
  have hj := Nat.sub_add_cancel h₂
  have hh : h.val = g.val ∨ h.val^2 + g.val^2 > 2 * h.val * g.val := by
    rcases lt_trichotomy h.val g.val with h'|h'|h'
    · exact Or.inr (by nlinarith)
    · exact Or.inl h'
    exact Or.inr (by nlinarith)
  simp only [Fin.ext_iff]
  rcases hh with a|a
  · have hgh : h = g := Fin.ext a
    subst g
    exact ⟨by nlinarith,by constructor <;> intro <;> first | omega | nlinarith⟩
  exact ⟨by nlinarith, fun hh => False.elim (by nlinarith),
    fun ⟨hh,_⟩ => by rw [hh] at a; nlinarith⟩

theorem copy_filter (hb' : b < 1) (hf : Weighted b f) (hq : 0 < q)
    (X : Triple I J K) (h : I → Fin q) (l : J → Fin q)
    (hl : ∀ i j k, X i j k ≠ 0 → h i = l j) :
    f (appendLabel X h) * (q:ℝ)^(1-b) ≤ 4 * q * f X := by
  classical
  let T : Triple (I × Fin q) (J × Fin q) (K × Fin q) := fun i j k => X i.1 j.1 k.1
  have ht : f T ≤ f X := by
    let A := fun i : I × Fin q => delta i.1
    let B := fun j : J × Fin q => delta j.1
    let C := fun k : K × Fin q => delta k.1
    have he : T = localImage A B C X := by
      funext i j k
      simp [T,A,B,C,localImage,delta,ite_mul]
    rw [he]
    exact hf.1 _ _ _ _
  let a := fun i : I × Fin q => q - (h i.1).val + i.2.val
  let c := fun j : J × Fin q => q - j.2.val
  let e := fun k : K × Fin q => k.2.val
  let U := slice a c e (2*q) T
  have hu : f U ≤ 4 * q * f X := by
    have h₁ := slice_bound hb' hf a c e T (show 2*q < 4*q by omega)
      (fun i j k => by unfold a c e; omega)
    push_cast at h₁
    exact h₁.trans (mul_le_mul_of_nonneg_left ht (by positivity))
  let A := fun i : I × Fin q => q^2 - (h i.1).val^2 + 2*(h i.1).val*i.2.val
  let B := fun j : J × Fin q => 2*(q^2 - (l j.1).val*j.2.val)
  let C := fun k : K × Fin q => k.2.val^2
  have support (i j k) (hn : U i j k ≠ 0) :
      X i.1 j.1 k.1 ≠ 0 ∧ k.2.val + i.2.val = (h i.1).val + j.2.val := by
    simp only [U,slice,T,a,c,e] at hn
    split at hn
    · exact ⟨hn,by omega⟩
    contradiction
  have hv := minimum_slice hb' hf A B C U (d := 3*q^2) (by
    intro i j k hn
    obtain ⟨hx,he⟩ := support i j k hn
    unfold A B C
    rw [← hl _ _ _ hx]
    exact (square_filter _ _ _ _ he).1)
  have he : f (grouped (appendLabel X h) (wire (Fin q))) = f (slice A B C (3*q^2) U) := by
    apply price_relabel hf.1 _ _ (Equiv.refl _) (Equiv.refl _) (Equiv.prodPUnit _)
    rintro ⟨i,v⟩ ⟨j,w⟩ ⟨⟨k,g⟩,s⟩
    have hu' : U (i,v) (j,w) (k,g) =
        if g.val + v.val = (h i).val + w.val then X i j k else 0 := by
      simp only [U,slice,T,a,c,e]
      split <;> split <;> first | rfl | omega
    by_cases hx : X i j k = 0
    · simp [grouped,appendLabel,slice,hu',hx]
    have hl' := hl _ _ _ hx
    by_cases hg : g.val + v.val = (h i).val + w.val
    · have hh := (square_filter (h i) v w g hg).2
      simp [grouped,appendLabel,wire,delta,slice,A,B,C,← hl',hu',hg,hh]
      grind
    have hh : ¬(g = h i ∧ v = w) := by rintro ⟨rfl,rfl⟩; exact hg rfl
    simp [grouped,appendLabel,wire,delta,slice,hu',hg]
    grind
  have hw : f (wire (Fin q)) = (q:ℝ)^(1-b) := by simpa using hf.2.2.2 (Fin q)
  have hm : f (grouped (appendLabel X h) (wire (Fin q))) =
      f (appendLabel X h) * f (wire (Fin q)) := hf.2.2.1 _ _
  rw [← hw,← hm,he]
  exact hv.trans hu

theorem copy_power (hf : Weighted b f) (n : ℕ) (e : (Fin n → Fin q) ≃ Fin (q^n))
    (X : Triple I J K) (h : I → Fin q) :
    f (appendLabel (coordinates n X) (fun i => e (h ∘ i))) =
      f (appendLabel X h) ^ n := by
  rw [← weighted_power hf]
  let d := (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => K) (fun _ => Fin q)).trans
    (Equiv.prodCongr (Equiv.refl _) e)
  apply price_relabel hf.1 _ _ (Equiv.refl _) (Equiv.refl _) d.symm
  rintro i j ⟨k,g⟩
  by_cases hg : g = e (h ∘ i)
  · subst g
    simp [appendLabel,coordinates,d]
  have hh : ∃ w, e.symm g w ≠ h (i w) := by
    by_contra! hh
    exact hg (e.symm_apply_eq.mp (funext hh))
  obtain ⟨w,hw⟩ := hh
  rw [appendLabel,ite_eq_right hg,coordinates]
  exact (prod_eq_zero (mem_univ w) (by simp [appendLabel,d,hw])).symm

theorem copy_label (hb' : b < 1) (hf : Weighted b f) (hq : 0 < q)
    (X : Triple I J K) (h : I → Fin q) (l : J → Fin q)
    (hl : ∀ i j k, X i j k ≠ 0 → h i = l j) :
    f (appendLabel X h) ≤ f X * (q:ℝ)^b := by
  have hq' : 0 < (q:ℝ) := by positivity
  apply subexponential (c := 0) (d := 4)
    (mul_nonneg (weighted_nonneg hb' hf _) (by positivity))
  intro n _
  let e : (Fin n → Fin q) ≃ Fin (q^n) := Fintype.equivFinOfCardEq (by simp)
  have he := copy_filter hb' hf (pow_pos hq n) (coordinates n X)
    (fun i => e (h ∘ i)) (fun j => e (l ∘ j)) (by
      intro i j k hn
      exact congrArg e (funext fun s => hl _ _ _ (prod_ne_zero_iff.mp hn s (mem_univ s))))
  have ht : (0:ℝ) < (q:ℝ)^n := by positivity
  rw [copy_power hf n e, weighted_power hf, Nat.cast_pow, Real.rpow_sub ht,
     Real.rpow_one, ← Real.rpow_natCast_mul hq'.le, mul_comm (n:ℝ), Real.rpow_mul_natCast hq'.le] at he
  rw [mul_zero,zero_add,mul_pow]
  have hu : 0 < ((q:ℝ)^b)^n := by positivity
  field_simp at he
  convert he using 1
  ring

def markCopy (X : Triple (I × Fin q) (J × Fin q) K) :
    Triple (I × Fin q) (J × Fin q) (K × Fin q) := appendLabel X Prod.snd

theorem weighted_copy (hb' : b < 1) (hf : Weighted b f)
    (hq : 0 < q) (X : Triple (I × Fin q) (J × Fin q) K)
    (hl : ∀ i j k, X i j k ≠ 0 → i.2 = j.2) :
    f (markCopy X) ≤ f X * (q : ℝ) ^ b :=
  copy_label hb' hf hq X Prod.snd Prod.snd hl

end ATG.A
