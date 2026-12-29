module

public import ATG.Graphs.TypeGap

/-! Operations on finite samples that preserve the normalized price and
its excess over the three-entropy score. -/

@[expose] public section
noncomputable section
namespace ATG.Graphs

open ATG.A ATG.Types Filter Topology Real Finset Equiv
open scoped Classical

variable {D E I J K L : Type} [Fintype D] [Fintype E] [Fintype I] [Fintype J]
  [Fintype K] [Fintype L] {f : Evaluation}

omit [Fintype I] in
theorem empirical_reindex (x : D → I) (e : E ≃ D) :
    empirical (x ∘ e) = empirical x := by
  funext i
  rw [empirical,empirical,Fintype.card_congr e,tally_congr (x ∘ e) x e (fun _ => rfl)]

variable [Nonempty D] [DecidableEq D]

theorem entropy_congr {x : D → I} {u : D → K}
    (h : ∀ d e, x d = x e ↔ u d = u e) :
    entropy (empirical x) = entropy (empirical u) := by
  apply tendsto_nhds_unique (extent_tendsto x)
  apply (extent_tendsto u).congr
  intro n
  have hs : ∀ g t, permWord (copies u n) g = permWord (copies u n) t ↔
      permWord (copies x n) g = permWord (copies x n) t := by
    intro g t
    exact ⟨fun p => funext fun d => (h _ _).mpr (congrFun p d),
      fun p => funext fun d => (h _ _).mp (congrFun p d)⟩
  rw [extent_congr hs]

theorem empiricalFee_congr (hf : LocalRules f) (hp : Multiplicative f)
    {x : D → I} {y : D → J} {u : D → K} {v : D → L}
    (hx : ∀ d e, x d = x e ↔ u d = u e) (hy : ∀ d e, y d = y e ↔ v d = v e) :
    empiricalFee f x y = empiricalFee f u v := by
  apply tendsto_nhds_unique (empiricalFee_tendsto hf hp x y)
  apply (empiricalFee_tendsto hf hp u v).congr
  intro n
  apply congrArg (· / _)
  apply fee_congr hf.1
  · intro g t
    exact ⟨fun p => funext fun d => (hx _ _).mpr (congrFun p d),
      fun p => funext fun d => (hx _ _).mp (congrFun p d)⟩
  intro g t
  exact ⟨fun p => funext fun d => (hy _ _).mpr (congrFun p d),
    fun p => funext fun d => (hy _ _).mp (congrFun p d)⟩

theorem premium_congr (hf : LocalRules f) (hp : Multiplicative f)
    {x : D → I} {y : D → J} {u : D → K} {v : D → L}
    (hx : ∀ d e, x d = x e ↔ u d = u e) (hy : ∀ d e, y d = y e ↔ v d = v e) :
    premium f x y = premium f u v := by
  have he : ∀ d e, pair x y d = pair x y e ↔ pair u v d = pair u v e := by
    intro d e
    simp [pair,hx,hy]
  rw [premium,premium,empiricalFee_congr hf hp hx hy,entropy_congr hx,entropy_congr hy,
    entropy_congr he]

theorem premium_reverse (f : Evaluation) (x : D → I) (y : D → J) :
    premium (reverseSites f) y x = premium f x y := by
  have h : empiricalFee (reverseSites f) y x = empiricalFee f x y := by
    simp only [empiricalFee,batch,classFee,fee_reverse]
  have he : ∀ d e, pair y x d = pair y x e ↔ pair x y d = pair x y e := by
    intro d e
    simp [pair,and_comm]
  rw [premium,premium,h,entropy_congr he,add_comm (entropy (empirical y))]

theorem premium_reindex [DecidableEq E] [Nonempty E] (hf : LocalRules f) (hp : Multiplicative f)
    (x : D → I) (y : D → J) (e : E ≃ D) :
    premium f (x ∘ e) (y ∘ e) = premium f x y := by
  have he : empiricalFee f (x ∘ e) (y ∘ e) = empiricalFee f x y := by
    apply tendsto_nhds_unique (empiricalFee_tendsto hf hp (x ∘ e) (y ∘ e))
    apply (empiricalFee_tendsto hf hp x y).congr
    intro n
    rw [Fintype.card_congr e]
    apply congrArg (· / _)
    exact (classFee_reindex hf hp (prodCongr (Equiv.refl (Fin n)) e)
      (fun _ => rfl) (fun _ => rfl)).symm
  have h : pair (x ∘ e) (y ∘ e) = pair x y ∘ e := rfl
  rw [premium,premium,he,h,empirical_reindex,empirical_reindex,empirical_reindex]

theorem empiricalFee_copies (hf : LocalRules f) (hp : Multiplicative f)
    (x : D → I) (y : D → J) {k : ℕ} (hk : 0 < k) :
    empiricalFee f (copies x k) (copies y k) = empiricalFee f x y := by
  have : NeZero k := ⟨hk.ne'⟩
  have ht : Tendsto (fun n : ℕ => n*k) atTop atTop := tendsto_id.atTop_mul_const' hk
  apply tendsto_nhds_unique (empiricalFee_tendsto hf hp _ _)
  apply ((empiricalFee_tendsto hf hp x y).comp ht).congr
  intro n
  let e := (prodAssoc (Fin n) (Fin k) D).symm.trans
    (prodCongr finProdFinEquiv (Equiv.refl D))
  have he : batch f (copies x k) (copies y k) n = batch f x y (n*k) :=
    classFee_reindex hf hp e (fun _ => rfl) (fun _ => rfl)
  rw [he,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Function.comp_apply,Nat.cast_mul,mul_assoc]

theorem premium_copies (hf : LocalRules f) (hp : Multiplicative f)
    (x : D → I) (y : D → J) {k : ℕ} (hk : 0 < k) :
    premium f (copies x k) (copies y k) = premium f x y := by
  have he : pair (copies x k) (copies y k) = copies (pair x y) k := rfl
  rw [premium,premium,empiricalFee_copies hf hp x y hk,he,empirical_copies _ hk,
    empirical_copies _ hk,empirical_copies _ hk]

end ATG.Graphs
