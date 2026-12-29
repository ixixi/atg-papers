module

public import ATG.Graphs.ReverseBound

/-! Tensorizing two laws. The loss in the lower bound is at most
three halves of the mutual information between the two pairs. -/

@[expose] public section
noncomputable section
namespace ATG.Graphs

open ATG.A ATG.Types Filter Topology Real Finset Equiv
open scoped Classical

variable {A G I J K L : Type} [Fintype A] [Fintype I] [Fintype J] [Fintype K]
  [Fintype L] [Group G] [Fintype G] {f : Evaluation}

theorem join_fees (hf : LocalRules f) (hm : Multiplicative f)
    {x : G → I} {y : G → J} {u : G → K} {v : G → L}
    (hx : Homogeneous x) (hy : Homogeneous y) (hu : Homogeneous u) (hv : Homogeneous v) :
    fee f (pair x u) (pair y v) ≤ fee f x y + fee f u v ∧
    fee f x y + fee f u v ≤ fee f (pair x u) (pair y v) +
      3/2 * (extent (pair x y) + extent (pair u v) - extent (pair (pair x y) (pair u v))) := by
  let a := Prod.map x u
  let b := Prod.map y v
  have ha : Homogeneous a :=
    fun g i j h => Prod.ext (hx g.1 i.1 j.1 (congrArg Prod.fst h))
      (hu g.2 i.2 j.2 (congrArg Prod.snd h))
  have hb : Homogeneous b :=
    fun g i j h => Prod.ext (hy g.1 i.1 j.1 (congrArg Prod.fst h))
      (hv g.2 i.2 j.2 (congrArg Prod.snd h))
  let d := fun g : G => (g,g)
  have he : extent (pair a b) = extent (Prod.map (pair x y) (pair u v)) := by
    apply extent_congr
    rintro ⟨g,i⟩ ⟨k,j⟩
    simp [a,b,pair]
    tauto
  have he' : extent (pair a b ∘ d) = extent (pair (pair x y) (pair u v)) := by
    apply extent_congr
    intro g k
    simp [a,b,d,pair]
    tauto
  rw [← fee_mul hf hm]
  refine ⟨fee_le hf hm a b _ _ d (fun _ _ h => h) (fun _ _ h => h),?_⟩
  have h := reverse_orbit hf hm ha hb d
  rw [he,he',extent_prod] at h
  exact h

variable [DecidableEq A]

omit [Fintype A] [DecidableEq A] [Fintype I] [Fintype J] in
theorem perm_pair_fibres (x : A → I) (y : A → J) (g h : Perm A) :
    pair (permWord x) (permWord y) g = pair (permWord x) (permWord y) h ↔
      permWord (pair x y) g = permWord (pair x y) h := by
  constructor
  · intro he
    exact funext fun i => Prod.ext (congrFun (congrArg Prod.fst he) i)
      (congrFun (congrArg Prod.snd he) i)
  exact fun he => Prod.ext (funext fun i => congrArg Prod.fst (congrFun he i))
    (funext fun i => congrArg Prod.snd (congrFun he i))

theorem join_classes (hf : LocalRules f) (hm : Multiplicative f)
    (x : A → I) (y : A → J) (u : A → K) (v : A → L) :
    classFee f (pair x u) (pair y v) ≤ classFee f x y + classFee f u v ∧
    classFee f x y + classFee f u v ≤ classFee f (pair x u) (pair y v) +
      3/2 * (extent (permWord (pair x y)) + extent (permWord (pair u v)) -
        extent (permWord (pair (pair x y) (pair u v)))) := by
  have h := join_fees hf hm (perm_homogeneous x) (perm_homogeneous y)
    (perm_homogeneous u) (perm_homogeneous v)
  have he : ∀ g h, pair (pair (permWord x) (permWord y)) (pair (permWord u) (permWord v)) g =
      pair (pair (permWord x) (permWord y)) (pair (permWord u) (permWord v)) h ↔
      permWord (pair (pair x y) (pair u v)) g = permWord (pair (pair x y) (pair u v)) h := by
    intro g h
    rw [← perm_pair_fibres]
    exact Prod.mk.injEq _ _ _ _ |>.to_iff.trans
      (((perm_pair_fibres x y g h).and (perm_pair_fibres u v g h)).trans
        (Prod.mk.injEq _ _ _ _).to_iff.symm)
  rw [fee_congr hf.1 (perm_pair_fibres x u) (perm_pair_fibres y v),
    extent_congr (perm_pair_fibres x y),extent_congr (perm_pair_fibres u v),extent_congr he] at h
  exact h


theorem join_empirical [Nonempty A] (hf : LocalRules f) (hm : Multiplicative f)
    (x : A → I) (y : A → J) (u : A → K) (v : A → L) :
    empiricalFee f (pair x u) (pair y v) ≤ empiricalFee f x y + empiricalFee f u v ∧
    empiricalFee f x y + empiricalFee f u v ≤ empiricalFee f (pair x u) (pair y v) +
      3/2 * (entropy (empirical (pair x y)) + entropy (empirical (pair u v)) -
        entropy (empirical (pair (pair x y) (pair u v)))) := by
  have hl := empiricalFee_tendsto hf hm (pair x u) (pair y v)
  have hr := (empiricalFee_tendsto hf hm x y).add (empiricalFee_tendsto hf hm u v)
  have he := ((extent_tendsto (pair x y)).add (extent_tendsto (pair u v))).sub
    (extent_tendsto (pair (pair x y) (pair u v)))
  have h (n : ℕ) := join_classes hf hm (copies x n) (copies y n) (copies u n) (copies v n)
  constructor
  · apply le_of_tendsto_of_tendsto hl hr
    filter_upwards with n
    rw [← add_div]
    exact div_le_div_of_nonneg_right (h n).1 (by positivity)
  apply le_of_tendsto_of_tendsto hr (hl.add (he.const_mul (3/2)))
  filter_upwards with n
  rw [← add_div,← add_div,← sub_div,← mul_div_assoc,← add_div]
  exact div_le_div_of_nonneg_right (h n).2 (by positivity)

omit [DecidableEq A] in
theorem join_prices (hf : LocalRules f) (hm : Multiplicative f)
    (x : A → I) (y : A → J) (u : A → K) (v : A → L) {p : A → ℝ} (hp : p ∈ laws A) :
    typePrice f (pair x u) (pair y v) p ≤ typePrice f x y p + typePrice f u v p ∧
    typePrice f x y p + typePrice f u v p ≤ typePrice f (pair x u) (pair y v) p +
      3/2 * information (pair x y) (pair u v) p := by
  have : Nonempty A := laws_nonempty hp
  have hl := approx_limit hf hm (pair x u) (pair y v) hp
  have hr := (approx_limit hf hm x y hp).add (approx_limit hf hm u v hp)
  have he := ((entropy_approx (pair x y) hp).add (entropy_approx (pair u v) hp)).sub
    (entropy_approx (pair (pair x y) (pair u v)) hp)
  have h (n : ℕ) := by
    have : Nonempty (Sample n p) := sample_nonempty _ _
    exact join_empirical hf hm (x ∘ (Sigma.fst : Sample n p → A)) (y ∘ Sigma.fst)
      (u ∘ Sigma.fst) (v ∘ Sigma.fst)
  exact ⟨le_of_tendsto_of_tendsto hl hr (Eventually.of_forall fun n => (h n).1),
    le_of_tendsto_of_tendsto hr (hl.add (he.const_mul (3/2)))
    (Eventually.of_forall fun n => (h n).2)⟩

omit [DecidableEq A] in
theorem independent_prices (hf : LocalRules f) (hm : Multiplicative f)
    (x : A → I) (y : A → J) (u : A → K) (v : A → L) {p : A → ℝ} (hp : p ∈ laws A)
    (hi : information (pair x y) (pair u v) p = 0) :
    typePrice f (pair x u) (pair y v) p = typePrice f x y p + typePrice f u v p := by
  obtain ⟨hl,hr⟩ := join_prices hf hm x y u v hp
  rw [hi,mul_zero,add_zero] at hr
  exact le_antisymm hl hr


omit [DecidableEq A] in
theorem information_factor {x : A → I} {y : A → J} {p : A → ℝ} (hp : p ∈ laws A)
    (h : ∀ i j, marginal (pair x y) p (i,j) = marginal x p i * marginal y p j) :
    information x y p = 0 := by
  have he : p ∈ channelLaws x y (fun _ j => marginal y p j) := ⟨hp,h⟩
  rw [information,entropy_channel he,entropy_observe y p]
  ring

variable {B : Type} [Fintype B]

omit [Fintype A] [DecidableEq A] [Fintype B] in
def productLaw (p : A → ℝ) (q : B → ℝ) (a : A × B) : ℝ := p a.1 * q a.2

omit [DecidableEq A] in
theorem product_law {p : A → ℝ} {q : B → ℝ} (hp : p ∈ laws A) (hq : q ∈ laws B) :
    productLaw p q ∈ laws (A × B) := by
  refine ⟨fun a => mul_nonneg (hp.1 _) (hq.1 _),?_⟩
  simp [Fintype.sum_prod_type,productLaw,← mul_sum,hp.2,hq.2]

omit [DecidableEq A] in
theorem product_marginals {p : A → ℝ} {q : B → ℝ} (hp : p ∈ laws A) (hq : q ∈ laws B) :
    marginal Prod.fst (productLaw p q) = p ∧ marginal Prod.snd (productLaw p q) = q := by
  constructor
  · funext a
    rw [marginal,Fintype.sum_prod_type,sum_eq_single a]
    · simp [productLaw,← mul_sum,hq.2]
    · intro b _ h
      simp [h]
    · simp
  funext b
  rw [marginal,Fintype.sum_prod_type,sum_comm,sum_eq_single b]
  · simp [productLaw,← sum_mul,hp.2]
  · intro a _ h
    simp [h]
  · simp

omit [DecidableEq A] [Fintype I] [Fintype J] in
theorem product_push (x : A → I) (y : B → J) (p : A → ℝ) (q : B → ℝ) :
    marginal (Prod.map x y) (productLaw p q) =
      productLaw (marginal x p) (marginal y q) := by
  funext ⟨i,j⟩
  simp only [marginal,Fintype.sum_prod_type,productLaw,Prod.map_apply,sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  simp [ite_and,mul_ite,ite_mul]
  split_ifs <;> rfl

omit [DecidableEq A] in
theorem typePrice_product (hf : LocalRules f) (hm : Multiplicative f)
    (x : A → I) (y : A → J) (u : B → K) (v : B → L)
    {p : A → ℝ} {q : B → ℝ} (hp : p ∈ laws A) (hq : q ∈ laws B) :
    typePrice f (Prod.map x u) (Prod.map y v) (productLaw p q) =
      typePrice f x y p + typePrice f u v q := by
  have ht := product_law hp hq
  obtain ⟨h₁,h₂⟩ := product_marginals hp hq
  have hi : information (pair x y ∘ Prod.fst) (pair u v ∘ Prod.snd) (productLaw p q) = 0 := by
    apply information_factor ht
    intro i j
    change marginal (Prod.map (pair x y) (pair u v)) _ _ = _
    rw [product_push,push_twice,push_twice,h₁,h₂]
    rfl
  have hh := independent_prices hf hm (x ∘ Prod.fst) (y ∘ Prod.fst) (u ∘ Prod.snd)
    (v ∘ Prod.snd) ht hi
  rw [← typePrice_push hf hm x y Prod.fst ht,← typePrice_push hf hm u v Prod.snd ht,h₁,h₂] at hh
  exact hh

end ATG.Graphs
