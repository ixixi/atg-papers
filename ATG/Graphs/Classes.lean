module

public import ATG.Graphs.WordEntropy
public import Mathlib.Analysis.Subadditive

/-! Concatenation and comparison of exact type prices. -/

@[expose] public section
noncomputable section
namespace ATG.Graphs

open ATG.A Finset Equiv Real
open scoped Classical

variable {D E I J K L : Type} [Fintype D] [Fintype E] [Fintype I] [Fintype J]
  [Fintype K] [Fintype L] {f : Evaluation}

theorem fee_le [Nonempty D] (hf : LocalRules f) (hp : Multiplicative f)
    (l : E → I) (r : E → J) (x : D → K) (y : D → L) (p : D → E)
    (hx : ∀ d e, l (p d) = l (p e) → x d = x e)
    (hy : ∀ d e, r (p d) = r (p e) → y d = y e) :
    fee f x y ≤ fee f l r := by
  rw [fee,fee]
  exact mul_le_mul_of_nonneg_left (log_le_log (edges_pos hf hp x y)
    (edges_le hf.1 l r x y p hx hy)) (by norm_num)

theorem fee_nonneg [Nonempty D] (hf : LocalRules f) (hp : Multiplicative f)
    (x : D → I) (y : D → J) : 0 ≤ fee f x y := by
  rw [fee]
  apply mul_nonneg (by norm_num) (log_nonneg (weighted_pos (original_weight.mpr ⟨hf,hp⟩) ?_))
  obtain ⟨d⟩ := ‹Nonempty D›
  intro he
  simpa [edges] using congrFun (congrFun (congrFun he (x d)) d) (y d)

theorem fee_power (hf : LocalRules f) (hp : Multiplicative f)
    (l : E → I) (r : E → J) (D : Type) [Fintype D] [DecidableEq D] :
    fee f (fun a : D → E => l ∘ a) (fun a => r ∘ a) =
      Fintype.card D * fee f l r := by
  let e := Fintype.equivFin D
  have he : f (edges (fun a : D → E => l ∘ a) (fun a => r ∘ a)) =
      f (coordinates (Fintype.card D) (edges l r)) := by
    apply price_relabel hf.1 _ _ (e.arrowCongr (Equiv.refl _)) (e.arrowCongr (Equiv.refl _))
      (e.arrowCongr (Equiv.refl _))
    intro i a j
    by_cases h : i = l ∘ a ∧ j = r ∘ a
    · obtain ⟨rfl,rfl⟩ := h
      simp [edges,coordinates]
    obtain ⟨d,hd⟩ : ∃ d, ¬(i d = l (a d) ∧ j d = r (a d)) := by
      by_contra! hh
      exact h ⟨funext fun d => (hh d).1,funext fun d => (hh d).2⟩
    rw [edges,ite_eq_right h]
    exact (prod_eq_zero (mem_univ (e d)) (by simp [edges,hd])).symm
  rw [fee,fee,he,power_value hf hp,log_pow]
  ring

variable [DecidableEq D] [DecidableEq E]

def classFee (f : Evaluation) (x : D → I) (y : D → J) : ℝ :=
  fee f (permWord x) (permWord y)

omit [DecidableEq E] in
theorem classFee_le (hf : LocalRules f) (hp : Multiplicative f)
    (l : E → I) (r : E → J) (w : D → E) :
    classFee f (l ∘ w) (r ∘ w) ≤ Fintype.card D * fee f l r := by
  rw [← fee_power hf hp]
  exact fee_le hf hp _ _ _ _ (permWord w) (fun _ _ h => h) (fun _ _ h => h)

theorem classFee_reindex_le (hf : LocalRules f) (hp : Multiplicative f)
    {x : D → I} {y : D → J} {x' : E → I} {y' : E → J}
    (e : D ≃ E) (hx : ∀ d, x' (e d) = x d) (hy : ∀ d, y' (e d) = y d) :
    classFee f x y ≤ classFee f x' y' := by
  apply fee_le hf hp _ _ _ _ e.permCongr
  · intro g u hh
    funext d
    simpa [permWord,Equiv.permCongr,Equiv.equivCongr,hx] using congrFun hh (e d)
  intro g u hh
  funext d
  simpa [permWord,Equiv.permCongr,Equiv.equivCongr,hy] using congrFun hh (e d)

theorem classFee_reindex (hf : LocalRules f) (hp : Multiplicative f)
    {x : D → I} {y : D → J} {x' : E → I} {y' : E → J}
    (e : D ≃ E) (hx : ∀ d, x' (e d) = x d) (hy : ∀ d, y' (e d) = y d) :
    classFee f x y = classFee f x' y' :=
  le_antisymm (classFee_reindex_le hf hp e hx hy)
    (classFee_reindex_le hf hp e.symm (fun d => by simp [← hx]) (fun d => by simp [← hy]))

theorem classFee_concat (hf : LocalRules f) (hp : Multiplicative f)
    (x : D → I) (y : D → J) (x' : E → I) (y' : E → J) :
    classFee f x y + classFee f x' y' ≤ classFee f (Sum.elim x x') (Sum.elim y y') := by
  rw [classFee,classFee,← fee_mul hf hp]
  apply fee_le hf hp _ _ _ _ (fun t => Equiv.sumCongr t.1 t.2)
  · intro a b h
    exact Prod.ext (funext fun d => congrFun h (.inl d)) (funext fun e => congrFun h (.inr e))
  intro a b h
  exact Prod.ext (funext fun d => congrFun h (.inl d)) (funext fun e => congrFun h (.inr e))

end ATG.Graphs
