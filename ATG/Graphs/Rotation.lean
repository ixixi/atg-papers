module

public import ATG.A.Copying
public import ATG.Graphs.Rules

/-! Simultaneous selection of a family of labelled column lists.
The copying step precedes the separate linear maps on their last factors. -/

@[expose] public section
noncomputable section
namespace ATG.Graphs

open ATG.A Finset Real

variable {J L I K B W : Type} [Fintype J] [Fintype L] [Fintype I] [Fintype K]
  [Fintype B] [Fintype W] [DecidableEq I] [DecidableEq J] [DecidableEq B]
  [DecidableEq W] {f : Evaluation}

theorem select_columns (hm : MonotoneLocal f) (X : Matrix L J ℂ)
    (e : I → J × W) (he : Function.Injective e) :
    f (listTensor (Matrix.of fun z i => X z (e i).1)) ≤
      f (grouped (listTensor X) (wire W)) := by
  classical
  let A := fun i => delta (e i)
  let C := fun z : L => delta (z, ())
  have h : localImage A A C (grouped (listTensor X) (wire W)) =
      listTensor (Matrix.of fun z i => X z (e i).1) := by
    funext i j k
    simp only [localImage, A, C, delta, ite_mul, one_mul, zero_mul, Fintype.sum_ite_eq]
    by_cases hij : i = j
    · subst j
      simp [grouped,wire,delta,listTensor]
    have hn : ¬ ((e i).1 = (e j).1 ∧ (e i).2 = (e j).2) :=
      fun h => hij (he (Prod.ext h.1 h.2))
    by_cases hl : (e i).1 = (e j).1
    · have hr : (e i).2 ≠ (e j).2 := fun h => hn ⟨hl,h⟩
      simp [grouped,wire,delta,listTensor, hij, hr]
    simp [grouped,wire,delta,listTensor, hij, hl]
  rw [← h]
  exact hm _ _ _ _

theorem split_columns (hm : MonotoneLocal f)
    (X : Matrix L (I × B) ℂ) (Y : Matrix K I ℂ) (a : I × B → ℂ)
    (S : B → K → L → ℂ)
    (h : ∀ i b k, a (i,b) * ∑ z, S b k z * X z (i,b) = Y k i)
    (d : B ≃ Fin (Fintype.card B)) :
    f (grouped (listTensor Y) (listTensor (1 : Matrix B B ℂ))) ≤
      f (appendLabel (listTensor X) (fun i => d i.2)) := by
  classical
  let A := fun i j : I × B => if i = j then a i else 0
  let C := fun k : K × B => fun z : L × Fin (Fintype.card B) =>
    if z.2 = d k.2 then S k.2 k.1 z.1 else 0
  have he : localImage A delta C (appendLabel (listTensor X) (fun i => d i.2)) =
      grouped (listTensor Y) (listTensor (1 : Matrix B B ℂ)) := by
    funext ⟨i,b⟩ ⟨j,c⟩ ⟨k,t⟩
    by_cases hi : i = j
    · subst j
      by_cases hb : b = c
      · subst c
        by_cases ht : b = t
        · subst t
          simp [localImage, A, C, delta, ite_mul, mul_ite, grouped, listTensor,
            appendLabel, Fintype.sum_prod_type, h]
        simp [localImage, A, C, delta, ite_mul, mul_ite, grouped, listTensor,
          appendLabel, Fintype.sum_prod_type, ht, Ne.symm ht]
      simp [localImage, A, C, delta, ite_mul, mul_ite, grouped, listTensor, appendLabel, hb]
    simp [localImage, A, C, delta, ite_mul, mul_ite, grouped, listTensor, appendLabel, hi]
  rw [← he]
  exact hm _ _ _ _

/-- A common column list may be used up to |W| times per column. The maps
on the last factor depend on the block after its label has been copied. -/
theorem covered_columns [Nonempty B] [Nonempty W]
    (hf : LocalRules f) (hp : Multiplicative f)
    (X : Matrix L J ℂ) (Y : Matrix K I ℂ)
    (e : I × B → J × W) (he : Function.Injective e)
    (a : I × B → ℂ) (S : B → K → L → ℂ)
    (h : ∀ i b k, a (i,b) * ∑ z, S b k z * X z (e (i,b)).1 = Y k i)
    (hx : 0 < f (listTensor X)) (hy : 0 < f (listTensor Y)) :
    bits (f (listTensor Y)) + logb 2 (Fintype.card B) ≤
      bits (f (listTensor X)) + logb 2 (Fintype.card W) := by
  let d := Fintype.equivFin B
  let U := Matrix.of fun z i => X z (e i).1
  have hb : 0 < (Fintype.card B : ℝ) := by exact_mod_cast Fintype.card_pos
  have hw : 0 < (Fintype.card W : ℝ) := by exact_mod_cast Fintype.card_pos
  have hm := split_columns hf.1 U Y a S h d
  have hc := copy_label (by norm_num : (1:ℝ)/3 < 1) (original_weight.mpr ⟨hf,hp⟩)
    Fintype.card_pos (listTensor U) (fun i => d i.2) (fun i => d i.2)
    (by intro i j k hne; by_contra ne; have hij : i ≠ j := fun h => ne (h ▸ rfl); simp [listTensor,hij] at hne)
  have h₁ := (hm.trans hc).trans
    (mul_le_mul_of_nonneg_right (select_columns hf.1 X e he) (by positivity))
  have hy' : f (grouped (listTensor Y) (listTensor (1 : Matrix B B ℂ))) =
      f (listTensor Y) * f (listTensor (1 : Matrix B B ℂ)) := hp _ _
  have hx' : f (grouped (listTensor X) (wire W)) = f (listTensor X) * f (wire W) := hp _ _
  have hd : f (listTensor (1 : Matrix B B ℂ)) = (Fintype.card B : ℝ) := triple_diagonal hf B
  have hr : f (wire W) = (Fintype.card W : ℝ) ^ (2/3:ℝ) := hf.2.2 W
  rw [hy', hx', hd, hr] at h₁
  have h₂ := logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by positivity) h₁
  rw [logb_mul hy.ne' hb.ne', logb_mul (by positivity) (by positivity),
    logb_mul hx.ne' (by positivity), logb_rpow_eq_mul_logb_of_pos hw,
    logb_rpow_eq_mul_logb_of_pos hb] at h₂
  unfold bits
  linarith

end ATG.Graphs
