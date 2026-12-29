module

public import ATG.Graphs.Disclosure

/-! The type price in excess of the entropy score. Conditional laws are
compared by cross products so that null rows cause no division. -/

@[expose] public section
noncomputable section
namespace ATG.Graphs

open ATG.A ATG.Types Filter Topology Real Finset
open scoped Classical

variable {D E I J : Type} [Fintype D] [Fintype E]

def pair (x : D → I) (y : D → J) : D → I × J := fun d => (x d,y d)

theorem tally_concat (x : D → I) (u : E → I) (i : I) :
    tally (Sum.elim x u) i = tally x i + tally u i := by
  let e : {d // Sum.elim x u d = i} ≃ {d // x d = i} ⊕ {d // u d = i} :=
    { toFun := fun d => match d with
        | ⟨.inl a,h⟩ => .inl ⟨a,h⟩
        | ⟨.inr b,h⟩ => .inr ⟨b,h⟩
      invFun := Sum.elim (fun d => ⟨.inl d.val,d.property⟩) (fun d => ⟨.inr d.val,d.property⟩)
      left_inv := by rintro ⟨(a|b),h⟩ <;> rfl
      right_inv := by rintro (a|b) <;> rfl }
  rw [tally,Fintype.card_congr e,Fintype.card_sum]
  rfl

theorem tally_at (x : D → I) (d : D) : 0 < tally x (x d) :=
  Fintype.card_pos_iff.mpr ⟨⟨d,rfl⟩⟩

omit [Fintype D] [Fintype E] in
theorem pair_concat (x : D → I) (y : D → J) (u : E → I) (v : E → J) :
    pair (Sum.elim x u) (Sum.elim y v) = Sum.elim (pair x y) (pair u v) := by
  funext d
  cases d <;> rfl

def SharedChannel (x : D → I) (y : D → J) (u : E → I) (v : E → J) : Prop :=
  ∀ i j, tally x i * tally (pair u v) (i,j) = tally u i * tally (pair x y) (i,j)

theorem channel_flip {x : D → I} {y : D → J} {u : E → I} {v : E → J}
    (h : SharedChannel x y u v) : SharedChannel u v x y := fun i j => (h i j).symm

def rowCost (x : D → I) (y : D → J) (d : D) : ℝ :=
  log (tally x (x d)) - log (tally (pair x y) (pair x y d))

theorem cost_combine {a b c d : ℕ} (ha : 0 < a) (hb : 0 < b) (h : a*d = c*b) :
    log (↑(a+c) : ℝ) - log (↑(b+d) : ℝ) = log a - log b := by
  have he : ((a:ℝ)+c) * b = a * (b+d:ℝ) := by
    have ht : (a:ℝ)*d = c*(b:ℝ) := by exact_mod_cast h
    linarith
  push_cast
  have hs := congrArg log he
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity)] at hs
  linarith

theorem rowCost_concat {x : D → I} {y : D → J} {u : E → I} {v : E → J}
    (h : SharedChannel x y u v) :
    rowCost (Sum.elim x u) (Sum.elim y v) = Sum.elim (rowCost x y) (rowCost u v) := by
  funext d
  unfold rowCost
  rw [pair_concat,tally_concat,tally_concat]
  cases d with
  | inl d => exact cost_combine (tally_at x d) (tally_at (pair x y) d) (h _ _)
  | inr d =>
    rw [add_comm (tally x _),add_comm (tally (pair x y) _)]
    exact cost_combine (tally_at u d) (tally_at (pair u v) d) (channel_flip h _ _)

variable [Fintype I] [Fintype J]

theorem tally_sum_log (x : D → I) :
    ∑ d, log (tally x (x d)) = ∑ i, tally x i * log (tally x i) := by
  rw [← sum_fiberwise univ x]
  apply sum_congr rfl
  intro i _
  rw [sum_congr (g := fun _ => log (tally x i)) rfl
    (fun d hd => by rw [(mem_filter.mp hd).2])]
  rw [sum_const,nsmul_eq_mul]
  simp [tally,Fintype.card_subtype]

theorem rowCost_sum [Nonempty D] (x : D → I) (y : D → J) :
    ∑ d, rowCost x y d =
      Fintype.card D * (entropy (empirical (pair x y)) - entropy (empirical x)) := by
  simp only [rowCost,sum_sub_distrib,tally_sum_log,mul_sub,entropy_counts]
  ring

variable [DecidableEq D] [DecidableEq E] {f : Evaluation}

def premium (f : Evaluation) (x : D → I) (y : D → J) : ℝ :=
  empiricalFee f x y -
    (entropy (empirical x) + entropy (empirical y) + entropy (empirical (pair x y))) / 2

theorem premium_nonneg [Nonempty D] (hf : Both f) (x : D → I) (y : D → J) :
    0 ≤ premium f x y := sub_nonneg.mpr (empirical_dominance hf x y)

theorem premium_sum [Nonempty D] (f : Evaluation) (x : D → I) (y : D → J) :
    Fintype.card D * premium f x y =
      Fintype.card D * adjusted f x y - (∑ d, rowCost x y d) / 2 := by
  rw [rowCost_sum,premium,adjusted]
  ring

theorem premium_disclosure [Nonempty D] [Nonempty E] (hf : LocalRules f) (hp : Multiplicative f)
    {x : D → I} {y : D → J} {u : E → I} {v : E → J} (h : SharedChannel x y u v) :
    Fintype.card D * premium f x y + Fintype.card E * premium f u v ≤
      Fintype.card (D ⊕ E) * premium f (Sum.elim x u) (Sum.elim y v) := by
  rw [premium_sum,premium_sum,premium_sum,rowCost_concat h,Fintype.sum_sum_type]
  simp only [Sum.elim_inl,Sum.elim_inr]
  linarith [adjusted_disclosure hf hp x y u v]

end ATG.Graphs
