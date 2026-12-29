module

public import ATG.Graphs.Classes

/-! Regularization at rational joint laws, represented by finite samples. -/

@[expose] public section
noncomputable section
namespace ATG.Graphs

open ATG.A Equiv Filter Topology
open scoped Classical

variable {D I J : Type} [Fintype D] [DecidableEq D] [Fintype I] [Fintype J] {f : Evaluation}

def copies (x : D → I) (n : ℕ) : Fin n × D → I := x ∘ Prod.snd

def batch (f : Evaluation) (x : D → I) (y : D → J) (n : ℕ) : ℝ :=
  classFee f (copies x n) (copies y n)

theorem batch_subadditive (hf : LocalRules f) (hp : Multiplicative f)
    (x : D → I) (y : D → J) : Subadditive (fun n => -batch f x y n) := by
  intro n m
  let e := (sumProdDistrib (Fin n) (Fin m) D).symm.trans
    (prodCongr finSumFinEquiv (Equiv.refl D))
  have h := classFee_concat hf hp (copies x n) (copies y n) (copies x m) (copies y m)
  have ht : classFee f (Sum.elim (copies x n) (copies x m)) (Sum.elim (copies y n) (copies y m)) =
      classFee f (copies x (n+m)) (copies y (n+m)) :=
    classFee_reindex hf hp e (by rintro (d|d) <;> rfl) (by rintro (d|d) <;> rfl)
  rw [ht] at h
  dsimp only [batch]
  linarith

variable [Nonempty D]

theorem batch_bdd (hf : LocalRules f) (hp : Multiplicative f) (x : D → I) (y : D → J) :
    BddBelow (Set.range fun n => -batch f x y n / n) := by
  refine ⟨-(Fintype.card D * fee f x y),?_⟩
  rintro _ ⟨n,rfl⟩
  rcases eq_or_ne n 0 with rfl|hn
  · simp only [Nat.cast_zero,div_zero,neg_nonpos]
    exact mul_nonneg (by positivity) (fee_nonneg hf hp x y)
  have hh := classFee_le hf hp x y (Prod.snd : Fin n × D → D)
  rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] at hh
  rw [le_div_iff₀ (by positivity)]
  unfold batch copies
  linarith

def empiricalFee (f : Evaluation) (x : D → I) (y : D → J) : ℝ :=
  -sInf ((fun n : ℕ => -batch f x y n / n) '' Set.Ici 1) / (Fintype.card D : ℝ)

theorem empiricalFee_tendsto (hf : LocalRules f) (hp : Multiplicative f)
    (x : D → I) (y : D → J) :
    Tendsto (fun n => batch f x y n / ((n:ℝ) * Fintype.card D))
      atTop (𝓝 (empiricalFee f x y)) := by
  have h := ((batch_subadditive hf hp x y).tendsto_lim (batch_bdd hf hp x y)).neg.div_const
    (Fintype.card D : ℝ)
  simpa only [empiricalFee,Subadditive.lim,neg_div,neg_neg,div_div_eq_mul_div,
    div_mul_eq_div_div,div_mul_eq_div_div_swap] using h

theorem batch_le (hf : LocalRules f) (hp : Multiplicative f) (x : D → I) (y : D → J)
    {n : ℕ} (hn : 0 < n) :
    batch f x y n / ((n:ℝ) * Fintype.card D) ≤ empiricalFee f x y := by
  have h := (batch_subadditive hf hp x y).lim_le_div (batch_bdd hf hp x y) hn.ne'
  rw [Subadditive.lim,neg_div] at h
  rw [empiricalFee,div_mul_eq_div_div]
  exact div_le_div_of_nonneg_right (le_neg.mpr h) (by positivity)

end ATG.Graphs
