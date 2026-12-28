module

public import ATG.A.Graded

/-! Copying a cover index and decoding repeated labels. Repetitions
of one column must use distinct indices. Other slots may be vacant. -/

@[expose] public section
noncomputable section
namespace ATG.A
open Finset

variable {E J K : Type} [Fintype E] [DecidableEq E] [Fintype J] [DecidableEq J]
    [Fintype K] {b : ℝ} {f : Evaluation} {q a : ℕ}

def markList (W : Matrix K J ℂ) (g : J → Fin q) : Triple (J × Fin q) (J × Fin q) K :=
  fun i j k => if i = j ∧ g i.1 = i.2 then W k i.1 else 0

theorem mark_restrict (hm : MonotoneLocal f) (W : Matrix K J ℂ) (g : J → Fin q) :
    f (markList W g) ≤ f (listTensor W) := by
  let A := fun i : J × Fin q => fun j => if g i.1 = i.2 then delta i.1 j else 0
  classical
  have he : localImage A A delta (listTensor W) = markList W g := by
    funext i j k
    simp [localImage,A,delta,ite_mul,mul_ite,sum_ite_irrel,listTensor,markList]
    grind
  rw [← he]
  exact hm _ _ _ _

theorem decode_marked (hm : MonotoneLocal f) (W : Matrix K J ℂ) (g : J → Fin q)
    (M : Matrix J K ℂ) (hM : ∀ i j, g i = g j → (M * W) i j = delta i j)
    (hd : TripleDiagonal f) :
    (Fintype.card J : ℝ) ≤ f (markCopy (markList W g)) := by
  classical
  let A := fun i => delta (i,g i)
  let C := fun i (z : K × Fin q) => if g i = z.2 then M i z.1 else 0
  have he : localImage A A C (markCopy (markList W g)) = listTensor (1 : Matrix J J ℂ) := by
    funext i j k
    simp only [localImage,A,delta,ite_mul,one_mul,zero_mul,sum_ite_eq,mem_univ,↓reduceIte]
    simp [C,markCopy,markList,listTensor,ite_mul,Fintype.sum_prod_type,
      sum_ite_irrel,mul_ite]
    by_cases hij : i = j
    · subst j
      by_cases hki : g k = g i
      · simpa [Matrix.mul_apply, Matrix.one_apply, delta,hki] using hM k i hki
      · have hn : k ≠ i := fun h => hki (congrArg g h)
        simp [hki,hn]
    simp [hij]
  have hh : f (listTensor (1 : Matrix J J ℂ)) = (Fintype.card J : ℝ) := hd J
  rw [← hh,← he]
  exact hm _ _ _ _

def repeatedList (W : Matrix E E ℂ) (S : Finset E) (a : ℕ) : Matrix E (↥S × Fin a) ℂ :=
  Matrix.of fun k i => W k i.1.val

theorem repeat_restrict (hm : MonotoneLocal f) (W : Matrix E E ℂ) (S : Finset E) (a : ℕ) :
    f (listTensor (repeatedList W S a)) ≤ f (grouped (listTensor W) (wire (Fin a))) := by
  let A := fun i : ↥S × Fin a => delta (i.1.val, i.2)
  let C := fun i => fun z : E × Unit => delta i z.1
  have he : localImage A A C (grouped (listTensor W) (wire (Fin a))) =
      listTensor (repeatedList W S a) := by
    funext i j k
    simp only [localImage,A,delta,ite_mul,one_mul,zero_mul,sum_ite_eq,mem_univ,↓reduceIte]
    simp [C,grouped,listTensor,repeatedList,wire,delta,ite_mul,Fintype.sum_prod_type,
      mul_ite, Prod.ext_iff]
    grind
  rw [← he]
  exact hm _ _ _ _

theorem cover_bound (hs : SpectralCopying) (hb : 0 < b) (hb' : b < 1) (hf : Weighted b f)
    (W : Matrix E E ℂ) (S : Finset E) (ha : 0 < a) (hq : 0 < q)
    (G : Fin q → Finset E)
    (hD : ∀ l, ∃ M, Reads W (G l ∩ S) M)
    (hG : ∀ i ∈ S, a ≤ Fintype.card {l : Fin q // i ∈ G l}) :
    (S.card : ℝ) * ((a:ℝ) / q) ^ b ≤ f (listTensor W) := by
  classical
  choose M hM using hD
  have hx (i : S) : Nonempty (Fin a ↪ {l : Fin q // i.val ∈ G l}) :=
    Function.Embedding.nonempty_of_card_le ((Fintype.card_fin a).le.trans (hG i.val i.property))
  let u := fun i => (hx i).some
  let g := fun i : ↥S × Fin a => (u i.1 i.2).val
  let R : Matrix (↥S × Fin a) E ℂ := Matrix.of fun i k => M (g i) i.1.val k
  have hr (i j) (he : g i = g j) : (R * repeatedList W S a) i j = delta i j := by
    have hi : i.1.val ∈ G (g i) ∩ S := mem_inter.mpr ⟨(u i.1 i.2).property,i.1.property⟩
    have hj : j.1.val ∈ G (g i) ∩ S := by
      rw [he]
      exact mem_inter.mpr ⟨(u j.1 j.2).property,j.1.property⟩
    change (M (g i) * W) i.1.val j.1.val = _
    rw [hM _ _ hi _ hj]
    have hiff : i.1.val = j.1.val ↔ i = j := by
      refine ⟨fun e => ?_, fun h => by rw [h]⟩
      obtain ⟨i,k⟩ := i
      obtain ⟨j,l⟩ := j
      have hij : i = j := Subtype.ext e
      subst j
      exact Prod.ext rfl ((u i).injective (Subtype.ext he))
    simp only [delta,hiff]
  have hh := decode_marked hf.1 (repeatedList W S a) g R hr (weighted_diag hb' hf)
  have hmark := weighted_copy hs hb hb' hf hq (markList (repeatedList W S a) g) (by
    intro i j k hn
    by_cases he : i = j
    · rw [he]
    simp [markList,he] at hn)
  have ht := hh.trans (hmark.trans (mul_le_mul_of_nonneg_right
    ((mark_restrict hf.1 _ _).trans (repeat_restrict hf.1 W S a)) (by positivity)))
  have hw : f (grouped (listTensor W) (wire (Fin a))) = f (listTensor W) * f (wire (Fin a)) :=
    hf.2.2.1 _ _
  have hv : f (wire (Fin a)) = (Fintype.card (Fin a) : ℝ) ^ (1-b) := hf.2.2.2 _

  have h₁ : 0 < (a:ℝ) := by exact_mod_cast ha
  have h₂ : 0 < (q:ℝ) := by exact_mod_cast hq
  rw [hw,hv,Fintype.card_prod,Fintype.card_coe,Fintype.card_fin,Nat.cast_mul,
    Real.rpow_sub h₁,Real.rpow_one] at ht
  rw [Real.div_rpow h₁.le h₂.le]
  apply le_of_mul_le_mul_right _ h₁
  have h₃ : 0 < (a:ℝ)^b := by positivity
  have h₄ : 0 < (q:ℝ)^b := by positivity
  field_simp at ht ⊢
  linarith

end ATG.A
