module

public import ATG.Graphs.Classification

/-! Equal empirical laws have the same normalized price, independently
of the sample size. -/

@[expose] public section
noncomputable section
namespace ATG.Graphs

open ATG.A ATG.Types Filter Topology Real Finset Equiv
open scoped Classical

variable {D E I J : Type} [Fintype D] [Fintype E] [Fintype I] [Fintype J]
  [DecidableEq D] [DecidableEq E] [Nonempty D] [Nonempty E] {f : Evaluation}

theorem empiricalFee_reindex (hf : LocalRules f) (hp : Multiplicative f)
    {x : D → I} {y : D → J} {u : E → I} {v : E → J}
    (e : D ≃ E) (hx : ∀ d, u (e d) = x d) (hy : ∀ d, v (e d) = y d) :
    empiricalFee f x y = empiricalFee f u v := by
  apply tendsto_nhds_unique (empiricalFee_tendsto hf hp x y)
  apply (empiricalFee_tendsto hf hp u v).congr
  intro n
  rw [Fintype.card_congr e]
  apply congrArg (· / _)
  exact (classFee_reindex hf hp (prodCongr (Equiv.refl (Fin n)) e)
    (fun d => hx d.2) (fun d => hy d.2)).symm

theorem empiricalFee_same (hf : LocalRules f) (hp : Multiplicative f)
    {x : D → I} {y : D → J} {u : E → I} {v : E → J}
    (h : empirical (pair x y) = empirical (pair u v)) :
    empiricalFee f x y = empiricalFee f u v := by
  have hd : (0:ℝ) < Fintype.card D := by exact_mod_cast Fintype.card_pos
  have he : (0:ℝ) < Fintype.card E := by exact_mod_cast Fintype.card_pos
  have ht : tally (copies (pair x y) (Fintype.card E)) =
      tally (copies (pair u v) (Fintype.card D)) := by
    funext i
    rw [tally_copies,tally_copies,mul_comm (Fintype.card E),mul_comm (Fintype.card D)]
    exact_mod_cast (div_eq_div_iff hd.ne' he.ne').mp (congrFun h i)
  obtain ⟨e,heq⟩ := tally_equiv ht
  rw [← empiricalFee_copies hf hp x y (Fintype.card_pos (α := E)),
      ← empiricalFee_copies hf hp u v (Fintype.card_pos (α := D))]
  exact empiricalFee_reindex hf hp e (fun d => congrArg Prod.fst (heq d))
    (fun d => congrArg Prod.snd (heq d))

end ATG.Graphs
