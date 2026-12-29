module

public import ATG.Graphs.Message

/-! Continuity estimate for editing one empirical law into another,
including when either law has zero entries. -/

@[expose] public section
noncomputable section
namespace ATG.Graphs

open ATG.A ATG.Types Filter Topology Real Finset Equiv
open scoped Classical

variable {D E A I J : Type} [Fintype D] [Fintype E] [Fintype A] [Fintype I] [Fintype J]
  {f : Evaluation}

abbrev Rows (a : A → ℕ) := Σ i, Fin (a i)

theorem row_counts (a : A → ℕ) (i : A) :
    tally (Sigma.fst : Rows a → A) i = a i := by
  let u : Fin (a i) ≃ {d : Rows a // d.fst = i} :=
    { toFun := fun j => ⟨⟨i,j⟩,rfl⟩
      invFun := fun d => Fin.cast (congrArg a d.property) d.val.2
      left_inv := fun _ => rfl
      right_inv := by rintro ⟨⟨e,j⟩,rfl⟩; rfl }
  exact (Fintype.card_congr u.symm).trans (Fintype.card_fin _)

theorem row_size (a : A → ℕ) : Fintype.card (Rows a) = ∑ i, a i := by
  simp [Rows, Fintype.card_sigma]

def editLaw (p q : A → ℝ) : Option A → ℝ
  | none => ∑ i, min (p i) (q i)
  | some i => max (q i - p i) 0

def editCost (p q : A → ℝ) : ℝ := 3/2 * entropy (editLaw p q)

theorem continuous_edit : Continuous (fun s : (A → ℝ) × (A → ℝ) => editCost s.1 s.2) := by
  apply continuous_const.mul
  apply continuous_entropy.comp
  apply continuous_pi
  rintro (_|i)
  · exact continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp continuous_fst).min ((continuous_apply i).comp continuous_snd)
  exact (((continuous_apply i).comp continuous_snd).sub
    ((continuous_apply i).comp continuous_fst)).max continuous_const

theorem edit_zero {p : A → ℝ} (hp : p ∈ laws A) : editCost p p = 0 := by
  simp [editCost,entropy_eq,Fintype.sum_option,editLaw,hp.2]

omit [Fintype A] in
theorem message_count (x : E → A) (a : A) :
    tally (Sum.elim (fun _ : D => none) (some ∘ x)) (some a) = tally x a := by
  rw [tally_concat]
  simp [tally,Fintype.card_subtype]

omit [Fintype A] in
theorem message_common (x : E → A) :
    tally (Sum.elim (fun _ : D => none) (some ∘ x)) none = Fintype.card D := by
  rw [tally_concat]
  simp [tally,Fintype.card_subtype]


theorem edit_law_of_counts {x : D → A} {y : E → A} (hd : 0 < Fintype.card D)
    (hc : Fintype.card D = Fintype.card E)
    {U V : Type} [Fintype U] [Fintype V] (v : V → A)
    (hu : Fintype.card U = ∑ i, min (tally x i) (tally y i))
    (hv : ∀ i, tally v i = tally y i - tally x i)
    (ht : Fintype.card (U ⊕ V) = Fintype.card D) :
    empirical (Sum.elim (fun _ : U => none) (some ∘ v)) = editLaw (empirical x) (empirical y) := by
  have hn : (0:ℝ) < Fintype.card D := by exact_mod_cast hd
  funext i
  cases i with
  | none =>
    simp only [empirical,ht,← hc,editLaw,message_common,hu,Nat.cast_sum,Finset.sum_div]
    apply sum_congr rfl
    intro i _
    rcases le_total (tally x i) (tally y i) with h|h
    · rw [min_eq_left h,min_eq_left (div_le_div_of_nonneg_right (by exact_mod_cast h) hn.le)]
    rw [min_eq_right h,min_eq_right (div_le_div_of_nonneg_right (by exact_mod_cast h) hn.le)]
  | some i =>
    simp only [empirical,ht,← hc,editLaw,message_count,hv,← sub_div]
    rcases le_total (tally x i) (tally y i) with h|h
    · rw [Nat.cast_sub h,max_eq_left (div_nonneg (sub_nonneg.mpr (by exact_mod_cast h)) hn.le)]
    rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,zero_div,
      max_eq_right (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (by exact_mod_cast h)) hn.le)]

omit [Fintype D] [Fintype E] [Fintype I] [Fintype A] in
theorem recover_edit (u v : E → A) (a : D → A) (l : A → I)
    (s t : D ⊕ E)
    (h : l (Sum.elim a u s) = l (Sum.elim a u t))
    (hm : Sum.elim (fun _ : D => none) (some ∘ v) s =
      Sum.elim (fun _ : D => none) (some ∘ v) t) :
    l (Sum.elim a v s) = l (Sum.elim a v t) := by
  cases s <;> cases t <;> simp_all


variable [DecidableEq D] [DecidableEq E] [Nonempty D] [Nonempty E]

theorem empiricalFee_observations (hf : LocalRules f) (hp : Multiplicative f)
    (l : A → I) (r : A → J) {x : D → A} {y : E → A} (h : empirical x = empirical y) :
    empiricalFee f (l ∘ x) (r ∘ x) = empiricalFee f (l ∘ y) (r ∘ y) := by
  apply empiricalFee_same hf hp
  change empirical (pair l r ∘ x) = empirical (pair l r ∘ y)
  rw [empirical_marginal,empirical_marginal,push_twice,push_twice,← empirical_marginal,
    ← empirical_marginal,h]

omit [DecidableEq D] [DecidableEq E] [Nonempty D] [Nonempty E] in
theorem empirical_of_tally {x : D → A} {y : E → A} (h : tally x = tally y) :
    empirical x = empirical y := by
  have hc := tally_sum x
  rw [h,tally_sum] at hc
  funext i
  rw [empirical,empirical,h,hc]

theorem edit_equal_size (hf : LocalRules f) (hp : Multiplicative f)
    (l : A → I) (r : A → J) (x : D → A) (y : E → A)
    (hc : Fintype.card D = Fintype.card E) :
    empiricalFee f (l ∘ y) (r ∘ y) ≤
      empiricalFee f (l ∘ x) (r ∘ x) + editCost (empirical x) (empirical y) := by
  let a := fun i => min (tally x i) (tally y i)
  let b := fun i => tally x i - tally y i
  let c := fun i => tally y i - tally x i
  let s := (Sigma.fst : Rows a → A)
  let u := (Sigma.fst : Rows b → A)
  have hab (i : A) : a i + b i = tally x i := by unfold a b; omega
  have hac (i : A) : a i + c i = tally y i := by unfold a c; omega
  have hx : tally (Sum.elim s u) = tally x := by
    funext i
    rw [tally_concat,row_counts,row_counts,hab]
  have hx' := tally_sum (Sum.elim s u)
  rw [hx,tally_sum] at hx'
  have hbc : Fintype.card (Rows b) = Fintype.card (Rows c) := by
    rw [row_size,row_size]
    apply Nat.add_left_cancel (n := ∑ i, a i)
    rw [← sum_add_distrib,← sum_add_distrib]
    simp only [hab,hac,tally_sum,hc]
  let e := Fintype.equivOfCardEq hbc
  let v : Rows b → A := Sigma.fst ∘ e
  have hv (i : A) : tally v i = c i := by
    rw [tally_congr v (Sigma.fst : Rows c → A) e (fun _ => rfl),row_counts]
  have hy : tally (Sum.elim s v) = tally y := by
    funext i
    rw [tally_concat,row_counts,hv,hac]
  have : Nonempty (Rows a ⊕ Rows b) := Fintype.card_pos_iff.mp (hx' ▸ Fintype.card_pos (α := D))
  have hm := edit_law_of_counts (x:=x) (y:=y) (U:=Rows a) Fintype.card_pos hc v
    (row_size a) hv hx'.symm
  rw [← empiricalFee_observations hf hp l r (empirical_of_tally hy),
    ← empiricalFee_observations hf hp l r (empirical_of_tally hx),editCost,← hm]
  exact empirical_message hf hp _ _ _ _ _ (recover_edit u v s l) (recover_edit u v s r)


theorem edit_bound (hf : LocalRules f) (hp : Multiplicative f)
    (l : A → I) (r : A → J) (x : D → A) (y : E → A) :
    empiricalFee f (l ∘ y) (r ∘ y) ≤
      empiricalFee f (l ∘ x) (r ∘ x) + editCost (empirical x) (empirical y) := by
  have hx := Fintype.card_pos (α := D)
  have hy := Fintype.card_pos (α := E)
  have h := edit_equal_size hf hp l r (copies x (Fintype.card E)) (copies y (Fintype.card D))
    (by simp [mul_comm])
  rw [empiricalFee_observations hf hp l r (empirical_copies x hy),
      empiricalFee_observations hf hp l r (empirical_copies y hx),
      empirical_copies x hy,empirical_copies y hx] at h
  exact h

end ATG.Graphs
