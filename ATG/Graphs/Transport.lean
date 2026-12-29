module

public import ATG.Graphs.Channel

/-! Transport of all three functionals along changes of sample space
and injective relabellings of the observed letters. -/

@[expose] public section
noncomputable section
namespace ATG.Graphs

open ATG.A ATG.Types Filter Topology Real Finset Equiv
open scoped Classical

variable {A D I J K L : Type} [Fintype A] [Fintype D] [Fintype I] [Fintype J] [Fintype K]
  [Fintype L] {f : Evaluation} {p : A → ℝ}

theorem information_push (l : D → I) (r : D → J) (u : A → D) (p : A → ℝ) :
    information l r (marginal u p) = information (l ∘ u) (r ∘ u) p := by
  rw [information,information,← push_twice,← push_twice,← push_twice]
  rfl

theorem deficit_push (hf : LocalRules f) (hm : Multiplicative f)
    (l : D → I) (r : D → J) (u : A → D) (hp : p ∈ laws A) :
    deficit f l r (marginal u p) = deficit f (l ∘ u) (r ∘ u) p := by
  rw [deficit,deficit,typePrice_push hf hm l r u hp,← push_twice,← push_twice]

theorem gain_push (hf : LocalRules f) (hm : Multiplicative f)
    (l : D → I) (r : D → J) (u : A → D) (hp : p ∈ laws A) :
    gain f l r (marginal u p) = gain f (l ∘ u) (r ∘ u) p := by
  rw [gain,gain,information_push,deficit_push hf hm l r u hp]

theorem observe_congr {x : A → I} {u : A → K} (p : A → ℝ)
    (hx : ∀ a b, x a = x b ↔ u a = u b) :
    entropy (marginal x p) = entropy (marginal u p) := by
  rw [entropy_observe,entropy_observe]
  simp only [marginal,hx]

theorem information_congr {x : A → I} {u : A → K} {y : A → J} {v : A → L}
    (p : A → ℝ) (hx : ∀ a b, x a = x b ↔ u a = u b)
    (hy : ∀ a b, y a = y b ↔ v a = v b) :
    information x y p = information u v p := by
  have h : ∀ a b, pair x y a = pair x y b ↔ pair u v a = pair u v b := by
    intro a b
    simp [pair,hx,hy]
  rw [information,information,observe_congr p hx,observe_congr p hy,observe_congr p h]

theorem typePrice_congr (hf : LocalRules f) (hm : Multiplicative f)
    {x : A → I} {u : A → K} {y : A → J} {v : A → L}
    (hp : p ∈ laws A) (hx : ∀ a b, x a = x b ↔ u a = u b)
    (hy : ∀ a b, y a = y b ↔ v a = v b) : typePrice f x y p = typePrice f u v p := by
  have : Nonempty A := laws_nonempty hp
  apply tendsto_nhds_unique (approx_limit hf hm x y hp)
  apply (approx_limit hf hm u v hp).congr
  intro n
  have : Nonempty (Sample n p) := sample_nonempty _ _
  exact (empiricalFee_congr hf hm (x:=x ∘ (Sigma.fst : Sample n p → A)) (y:=y ∘ Sigma.fst)
    (u:=u ∘ Sigma.fst) (v:=v ∘ Sigma.fst) (fun a b => hx a.1 b.1)
    (fun a b => hy a.1 b.1)).symm

theorem deficit_congr (hf : LocalRules f) (hm : Multiplicative f)
    {x : A → I} {u : A → K} {y : A → J} {v : A → L}
    (hp : p ∈ laws A) (hx : ∀ a b, x a = x b ↔ u a = u b)
    (hy : ∀ a b, y a = y b ↔ v a = v b) : deficit f x y p = deficit f u v p := by
  rw [deficit,deficit,typePrice_congr hf hm hp hx hy,observe_congr p hx,observe_congr p hy]

theorem gain_congr (hf : LocalRules f) (hm : Multiplicative f)
    {x : A → I} {u : A → K} {y : A → J} {v : A → L}
    (hp : p ∈ laws A) (hx : ∀ a b, x a = x b ↔ u a = u b)
    (hy : ∀ a b, y a = y b ↔ v a = v b) : gain f x y p = gain f u v p := by
  rw [gain,gain,information_congr p hx hy,deficit_congr hf hm hp hx hy]

theorem information_reverse (x : A → I) (y : A → J) (p : A → ℝ) :
    information y x p = information x y p := by
  have h : ∀ a b, pair y x a = pair y x b ↔ pair x y a = pair x y b := by
    intro a b
    simp [pair,and_comm]
  rw [information,information,observe_congr p h,add_comm]

theorem gain_reverse (f : Evaluation) (x : A → I) (y : A → J) (p : A → ℝ) :
    gain (reverseSites f) y x p = gain f x y p := by
  rw [gain,gain,information_reverse x y p,deficit_reverse]

end ATG.Graphs
