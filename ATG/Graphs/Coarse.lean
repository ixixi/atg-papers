module

public import ATG.Graphs.Maximum

/-! A refinement is specified by one label on a homogeneous fibre.
Consequently the deficit is monotone under either local coarsening. -/

@[expose] public section
noncomputable section
namespace ATG.Graphs

open ATG.A ATG.Types Filter Topology Real Finset Equiv
open scoped Classical

variable {G I J K D : Type} [Group G] [Fintype G] [Fintype I] [Fintype J] [Fintype K]
  [Fintype D] {f : Evaluation}

omit [Fintype I] [Fintype K] in
theorem fibre_extent {x : G → I} {b : G → K} (hx : Homogeneous x) (hb : Homogeneous b)
    (hc : ∀ g h, x g = x h → b g = b h) :
    extent b + extent (x ∘ fibreInc b) ≤ extent x := by
  have : Nonempty {g // b g = b 1} := ⟨⟨1,rfl⟩⟩
  let B := univ.image b
  let W := univ.image (x ∘ fibreInc b)
  let U := univ.image x
  have h₁ (i : B) : ∃ g, b g = i.val := by
    obtain ⟨g,_,hg⟩ := mem_image.mp i.property
    exact ⟨g,hg⟩
  have h₂ (w : W) : ∃ g, b g = b 1 ∧ x g = w.val := by
    obtain ⟨g,_,hg⟩ := mem_image.mp w.property
    exact ⟨g.val,g.property,hg⟩
  choose a ha using h₁
  choose c hc' using h₂
  let p : B × W → U := fun z => ⟨x (a z.1 * c z.2),mem_image_of_mem _ (mem_univ _)⟩
  have he (i : B) (w : W) : b (a i * c w) = i.val := by
    rw [hb (a i) _ _ (hc' w).1,mul_one,ha]
  have hi : Function.Injective p := by
    rintro ⟨i,w⟩ ⟨j,t⟩ h
    have hh : x (a i * c w) = x (a j * c t) := congrArg Subtype.val h
    have hij : i = j := Subtype.ext ((he i w).symm.trans ((hc _ _ hh).trans (he j t)))
    subst j
    exact Prod.ext rfl (Subtype.ext ((hc' w).2.symm.trans ((hx.cancel hh).trans (hc' t).2)))
  have hv : volume b * volume (x ∘ fibreInc b) ≤ volume x := by
    have ht := Fintype.card_le_of_injective p hi
    rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_coe,Fintype.card_coe] at ht
    exact ht
  have hu := volume_pos b
  have hw := volume_pos (x ∘ fibreInc b)
  unfold extent
  rw [← log_mul (by positivity) (by positivity),← Nat.cast_mul]
  exact log_le_log (by positivity) (by exact_mod_cast hv)

theorem fee_coarse (hf : LocalRules f) (hm : Multiplicative f)
    {x : G → I} {b : G → K} (hx : Homogeneous x) (hb : Homogeneous b)
    (hc : ∀ g h, x g = x h → b g = b h) (y : G → J) :
    fee f x y - extent x ≤ fee f b y - extent b := by
  have : Nonempty {g // b g = b 1} := ⟨⟨1,rfl⟩⟩
  have hr (i : K) : ∃ g : G, i ∈ Set.range b → b g = i := by
    by_cases h : i ∈ Set.range b
    · exact ⟨_,fun _ => h.choose_spec⟩
    exact ⟨1,fun h' => False.elim (h h')⟩
  choose a ha using hr
  have ht (g : G) : b ((a (b g))⁻¹*g) = b 1 := by
    simpa using hb (a (b g))⁻¹ _ _ (ha (b g) ⟨g,rfl⟩).symm
  let c := fun g : G => (⟨_,ht g⟩ : {g // b g = b 1})
  let t := fun _ : {g // b g = b 1} => ()
  have h : fee f x y ≤ fee f b y + extent (x ∘ fibreInc b) := by
    rw [← star_price hf _ t (fun _ _ => rfl),← fee_mul hf hm]
    apply fee_le hf hm _ _ _ _ (fun g => (g,c g))
    · intro g k he
      have h₁ : b g = b k := congrArg Prod.fst he
      have h₂ : x ((a (b g))⁻¹*g) = x ((a (b k))⁻¹*k) := congrArg Prod.snd he
      rw [h₁] at h₂
      exact hx.cancel h₂
    exact fun _ _ he => congrArg Prod.fst he
  linarith only [h,fibre_extent hx hb hc]


theorem empirical_coarse [DecidableEq D] [Nonempty D] (hf : LocalRules f) (hm : Multiplicative f)
    {x : D → I} {b : D → K} (y : D → J) (hc : ∀ d e, x d = x e → b d = b e) :
    empiricalFee f x y - entropy (empirical x) ≤ empiricalFee f b y - entropy (empirical b) := by
  apply le_of_tendsto_of_tendsto ((empiricalFee_tendsto hf hm x y).sub (extent_tendsto x))
    ((empiricalFee_tendsto hf hm b y).sub (extent_tendsto b))
  filter_upwards with n
  rw [← sub_div,← sub_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact fee_coarse hf hm (perm_homogeneous (copies x n)) (perm_homogeneous (copies b n))
    (fun g k h => funext fun d => hc _ _ (congrFun h d)) (permWord (copies y n))

variable {p : D → ℝ}

theorem deficit_coarse (hf : LocalRules f) (hm : Multiplicative f)
    {x : D → I} {b : D → K} (y : D → J) (hp : p ∈ laws D)
    (hc : ∀ d e, x d = x e → b d = b e) : deficit f b y p ≤ deficit f x y p := by
  have : Nonempty D := laws_nonempty hp
  have h : typePrice f x y p - entropy (marginal x p) ≤
      typePrice f b y p - entropy (marginal b p) := by
    apply le_of_tendsto_of_tendsto ((approx_limit hf hm x y hp).sub (entropy_approx x hp))
      ((approx_limit hf hm b y hp).sub (entropy_approx b hp))
    filter_upwards with n
    have : Nonempty (Sample n p) := sample_nonempty _ _
    exact empirical_coarse hf hm (x:=x ∘ (Sigma.fst : Sample n p → D))
      (b:=b ∘ Sigma.fst) (y ∘ Sigma.fst) (fun d e => hc d.1 e.1)
  unfold deficit
  linarith only [h]

theorem deficit_reverse (f : Evaluation) (x : D → I) (y : D → J) (p : D → ℝ) :
    deficit (reverseSites f) y x p = deficit f x y p := by
  rw [deficit,deficit,typePrice_reverse,add_comm]

theorem deficit_coarse_right (hf : Both f) (x : D → I)
    {y : D → J} {b : D → K} (hp : p ∈ laws D)
    (hc : ∀ d e, y d = y e → b d = b e) : deficit f x b p ≤ deficit f x y p := by
  rw [← deficit_reverse,← deficit_reverse f]
  exact deficit_coarse hf.2.1 hf.2.2 x hp hc

end ATG.Graphs
