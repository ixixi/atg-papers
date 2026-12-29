module

public import ATG.Graphs.Dominance

/-! A one-sided entropy correction under concatenation. The two words
need not have disjoint supports. -/

@[expose] public section
noncomputable section
namespace ATG.Graphs

open ATG.A ATG.Types Equiv Filter Topology Real Finset
open scoped Classical

variable {D E I J : Type} [Fintype D] [Fintype E] [Fintype I] [Fintype J]
  [DecidableEq D] [DecidableEq E] {f : Evaluation}

def adjustedClass (f : Evaluation) (x : D → I) (y : D → J) : ℝ :=
  classFee f x y - extent (permWord x) - extent (permWord y) / 2

omit [Fintype I] [Fintype D] [Fintype E] [DecidableEq D] [DecidableEq E] in
theorem perm_split (x : D → I) (u : E → I) (g h : Perm D × Perm E) :
    (permWord (Sum.elim x u) (Equiv.sumCongr g.1 g.2) =
      permWord (Sum.elim x u) (Equiv.sumCongr h.1 h.2)) ↔
    Prod.map (permWord x) (permWord u) g = Prod.map (permWord x) (permWord u) h := by
  constructor
  · intro he
    exact Prod.ext (funext fun d => congrFun he (.inl d)) (funext fun e => congrFun he (.inr e))
  intro he
  funext s
  cases s with
  | inl d => exact congrFun (congrArg Prod.fst he) d
  | inr e => exact congrFun (congrArg Prod.snd he) e

theorem adjusted_concat (hf : LocalRules f) (hp : Multiplicative f)
    (x : D → I) (y : D → J) (u : E → I) (v : E → J) :
    adjustedClass f x y + adjustedClass f u v ≤ adjustedClass f (Sum.elim x u) (Sum.elim y v) := by
  let p := fun g : Perm D × Perm E => Equiv.sumCongr g.1 g.2
  have h := orbit_bound hf hp (perm_homogeneous (Sum.elim x u)) (perm_homogeneous (Sum.elim y v)) p
  have h₁ : ∀ g h, (permWord (Sum.elim x u) ∘ p) g = (permWord (Sum.elim x u) ∘ p) h ↔
      Prod.map (permWord x) (permWord u) g = Prod.map (permWord x) (permWord u) h :=
    perm_split x u
  have h₂ : ∀ g h, (permWord (Sum.elim y v) ∘ p) g = (permWord (Sum.elim y v) ∘ p) h ↔
      Prod.map (permWord y) (permWord v) g = Prod.map (permWord y) (permWord v) h :=
    perm_split y v
  rw [fee_congr hf.1 h₁ h₂, extent_congr h₁, extent_congr h₂, fee_mul hf hp,
    extent_prod,extent_prod] at h
  unfold adjustedClass classFee
  linarith

def adjusted (f : Evaluation) (x : D → I) (y : D → J) : ℝ :=
  empiricalFee f x y - entropy (empirical x) - entropy (empirical y) / 2

theorem adjusted_limit [Nonempty D] (hf : LocalRules f) (hp : Multiplicative f)
    (x : D → I) (y : D → J) :
    Tendsto (fun n => adjustedClass f (copies x n) (copies y n) / (n:ℝ)) atTop
      (𝓝 (Fintype.card D * adjusted f x y)) := by
  have hd : (0:ℝ) < Fintype.card D := by exact_mod_cast Fintype.card_pos
  have h := (((empiricalFee_tendsto hf hp x y).sub (extent_tendsto x)).sub
    ((extent_tendsto y).div_const 2)).const_mul (Fintype.card D:ℝ)
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  unfold adjustedClass batch
  field_simp

omit [Fintype I] [DecidableEq D] [DecidableEq E] in
theorem extent_precomp (u : E → I) (e : D ≃ E) : extent (u ∘ e) = extent u := by
  rw [extent,extent,volume,volume,← image_image]
  have hu : univ.image e = univ := by
    ext k
    exact iff_of_true (mem_image.mpr ⟨_,mem_univ _,e.apply_symm_apply k⟩) (mem_univ k)
  rw [hu]

omit [Fintype I] in
theorem extent_reindex {x : D → I} {u : E → I} (e : D ≃ E) (h : ∀ d, u (e d) = x d) :
    extent (permWord x) = extent (permWord u) := by
  have he : ∀ g k, permWord x g = permWord x k ↔
      (permWord u ∘ e.permCongr) g = (permWord u ∘ e.permCongr) k := by
    intro g k
    constructor
    · intro hh
      funext j
      obtain ⟨d,rfl⟩ := e.surjective j
      simpa [permWord,permCongr,equivCongr,h] using congrFun hh d
    intro hh
    funext d
    simpa [permWord,permCongr,equivCongr,h] using congrFun hh (e d)
  rw [extent_congr he,extent_precomp]

theorem adjusted_disclosure [Nonempty D] [Nonempty E] (hf : LocalRules f)
    (hp : Multiplicative f) (x : D → I) (y : D → J) (u : E → I) (v : E → J) :
    Fintype.card D * adjusted f x y + Fintype.card E * adjusted f u v ≤
      Fintype.card (D ⊕ E) * adjusted f (Sum.elim x u) (Sum.elim y v) := by
  apply le_of_tendsto_of_tendsto ((adjusted_limit hf hp x y).add (adjusted_limit hf hp u v))
    (adjusted_limit hf hp (Sum.elim x u) (Sum.elim y v))
  filter_upwards with n
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply (adjusted_concat hf hp _ _ _ _).trans
  let e := (prodSumDistrib (Fin n) D E).symm
  have hx : ∀ d, copies (Sum.elim x u) n (e d) =
      Sum.elim (copies x n) (copies u n) d := by rintro (d|d) <;> rfl
  have hy : ∀ d, copies (Sum.elim y v) n (e d) =
      Sum.elim (copies y n) (copies v n) d := by rintro (d|d) <;> rfl
  unfold adjustedClass
  rw [classFee_reindex hf hp e hx hy,extent_reindex e hx,extent_reindex e hy]

end ATG.Graphs
