module

public import ATG.Graphs.Sharp

/-! Convexity of the type price minus three halves of the joint entropy. -/

@[expose] public section
noncomputable section
namespace ATG.Graphs

open ATG.A ATG.Types Filter Topology Real Finset Equiv
open scoped Classical

variable {D E I J : Type} [Fintype D] [Fintype E] [Fintype I] [Fintype J]
  [DecidableEq D] [DecidableEq E] {f : Evaluation}

def room (f : Evaluation) (x : D → I) (y : D → J) : ℝ :=
  3/2 * extent (permWord (pair x y)) - classFee f x y

theorem room_concat (hf : LocalRules f) (hm : Multiplicative f)
    (x : D → I) (y : D → J) (u : E → I) (v : E → J) :
    room f x y + room f u v ≤ room f (Sum.elim x u) (Sum.elim y v) := by
  let p := fun g : Perm D × Perm E => Equiv.sumCongr g.1 g.2
  let a := Sum.elim x u
  let b := Sum.elim y v
  have h := reverse_orbit hf hm (perm_homogeneous a) (perm_homogeneous b) p
  have h₁ : ∀ g h, (permWord a ∘ p) g = (permWord a ∘ p) h ↔
      Prod.map (permWord x) (permWord u) g = Prod.map (permWord x) (permWord u) h :=
    perm_split x u
  have h₂ : ∀ g h, (permWord b ∘ p) g = (permWord b ∘ p) h ↔
      Prod.map (permWord y) (permWord v) g = Prod.map (permWord y) (permWord v) h :=
    perm_split y v
  have h₃ : ∀ g h, (pair (permWord a) (permWord b) ∘ p) g =
      (pair (permWord a) (permWord b) ∘ p) h ↔
      Prod.map (permWord (pair x y)) (permWord (pair u v)) g =
      Prod.map (permWord (pair x y)) (permWord (pair u v)) h := by
    intro g h
    rw [Function.comp_apply,Function.comp_apply,perm_pair_fibres,
      show pair a b = Sum.elim (pair x y) (pair u v) by funext d; cases d <;> rfl]
    exact perm_split _ _ g h
  rw [fee_congr hf.1 h₁ h₂,extent_congr (perm_pair_fibres a b),extent_congr h₃,
    fee_mul hf hm,extent_prod] at h
  unfold room classFee
  dsimp only [a,b] at h
  linarith

def slack (f : Evaluation) (x : D → I) (y : D → J) (p : D → ℝ) : ℝ :=
  3/2 * entropy (marginal (pair x y) p) - typePrice f x y p

theorem room_limit [Nonempty D] {A : Type} [Fintype A] (hf : LocalRules f)
    (hm : Multiplicative f) (l : A → I) (r : A → J) (w : D → A) :
    Tendsto (fun n => room f (copies (l ∘ w) n) (copies (r ∘ w) n) / (n:ℝ)) atTop
      (𝓝 (Fintype.card D * slack f l r (empirical w))) := by
  have hd : (0:ℝ) < Fintype.card D := by exact_mod_cast Fintype.card_pos
  rw [slack,typePrice_empirical hf hm,empirical_push]
  have h := (((extent_tendsto (pair l r ∘ w)).const_mul (3/2:ℝ)).sub
    (empiricalFee_tendsto hf hm (l ∘ w) (r ∘ w))).const_mul (Fintype.card D:ℝ)
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  unfold room batch
  rw [show pair (copies (l ∘ w) n) (copies (r ∘ w) n) = copies (pair l r ∘ w) n from rfl]
  field_simp

theorem slack_concave {A : Type} [Fintype A] (hf : LocalRules f) (hm : Multiplicative f)
    (l : A → I) (r : A → J) : ConcaveOn ℝ (laws A) (slack f l r) := by
  apply concat_concave _ (((continuous_entropy.comp (continuous_marginal (pair l r))).const_mul
    (3/2:ℝ)).continuousOn.sub (typePrice_continuous hf hm l r))
  intro D E _ _ _ _ x y
  apply le_of_tendsto_of_tendsto ((room_limit hf hm l r x).add (room_limit hf hm l r y))
    (room_limit hf hm l r (Sum.elim x y))
  filter_upwards with n
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply (room_concat hf hm _ _ _ _).trans
  let e := (prodSumDistrib (Fin n) D E).symm
  have hx : ∀ d, copies (l ∘ Sum.elim x y) n (e d) =
      Sum.elim (copies (l ∘ x) n) (copies (l ∘ y) n) d := by rintro (d|d) <;> rfl
  have hy : ∀ d, copies (r ∘ Sum.elim x y) n (e d) =
      Sum.elim (copies (r ∘ x) n) (copies (r ∘ y) n) d := by rintro (d|d) <;> rfl
  unfold room
  rw [classFee_reindex hf hm e hx hy,extent_reindex
    (x:=pair (Sum.elim (copies (l ∘ x) n) (copies (l ∘ y) n))
      (Sum.elim (copies (r ∘ x) n) (copies (r ∘ y) n))) (u:=pair (copies (l ∘ Sum.elim x y) n)
    (copies (r ∘ Sum.elim x y) n)) e (fun d => Prod.ext (hx d) (hy d))]

end ATG.Graphs
