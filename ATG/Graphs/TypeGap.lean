module

public import ATG.Graphs.TypeCover
public import ATG.Graphs.Extract

/-! The fixed circulant gap holds at the uniform type price itself.
The edge leg is written last in the planar bound and in the middle
in the copying lemmas. -/

@[expose] public section
noncomputable section
namespace ATG.Graphs

open ATG.Types ATG.A Real Finset
open scoped Classical

variable {E I J : Type} [Fintype E] [Fintype I] [Fintype J]

def middle (f : Evaluation) : Evaluation :=
  fun {_ _ _} [_] [_] [_] T => f (fun i j e => T i e j)

def System (f : Evaluation) : Prop := Planar f ∧ Both (middle f)

omit [Fintype I] in
theorem empirical_marginal (x : E → I) : empirical x = marginal x (flat E) := by
  funext i
  rw [empirical,tally,Fintype.card_subtype,marginal,← sum_filter]
  simp [flat,div_eq_mul_inv]

theorem entropy_injection (x : E → I) (p : E → ℝ) (hx : Function.Injective x) :
    entropy (marginal x p) = entropy p := by
  have he (e : E) : marginal x p (x e) = p e := by simp [marginal,hx.eq_iff]
  rw [entropy_eq,entropy_eq,sum_marginal_mul]
  simp only [he]

theorem premium_score [DecidableEq E] (f : Evaluation) (l : E → I) (r : E → J)
    (h : Function.Injective (pair l r)) :
    premium f l r = empiricalFee f l r - score l r (flat E) := by
  rw [premium,empirical_marginal,empirical_marginal,empirical_marginal,entropy_injection _ _ h,score]
  ring

theorem charge_middle (f : Evaluation) (l : E → I) (r : E → J) :
    charge f (fun i j e => edges l r i e j) = fee (middle f) l r := by
  have ht := log_pos (by norm_num : (1:ℝ) < 2)
  rw [charge,bits,logb,fee]
  change log 2 * (3/2 * (log (f (fun i j e => edges l r i e j)) / log 2)) =
    3/2 * log (f (fun i j e => edges l r i e j))
  field_simp

theorem fixed_type_gap (k : ℕ) (hk : 1000 ≤ k) :
    ∃ m : ℕ, ∃ _ : NeZero m, ∃ s : Word k → ZMod m,
      Function.Injective (pair Prod.fst (endpoint s)) ∧
      ∀ f : Evaluation, System f →
        log 2 / 2 < premium (middle f) Prod.fst (endpoint s) := by
  obtain ⟨m,hm,s,hs,ht,_,h⟩ := fixed_entropy_gap k hk
  refine ⟨m,hm,s,hs,fun f hf => ?_⟩
  have he : circulant s = fun i j e => edges Prod.fst (endpoint s) i e j := by
    funext i j e
    simp [circulant,edges,endpoint,stepSize]
  have hh := h f hf.1 _ flat_law
  rw [he,charge_middle] at hh
  rw [premium_score _ _ _ hs,transitive_exact hf.2.1.1 hf.2.1.2 ht]
  linarith

end ATG.Graphs
