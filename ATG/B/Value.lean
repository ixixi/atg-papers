module

public import ATG.B.Filters
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! A variational formula for one pair of independent endpoint tests. -/

@[expose] public section
noncomputable section

namespace ATG.B

open ATG.Types Finset

variable {E I J : Type*} {f : E → I} {g : E → J}
  {p r q : E → ℝ} {s t : ℝ}

/-- Include zero, so that impossible targets have a well-defined optimum. -/
def feasible (f : E → I) (g : E → J) (q p : E → ℝ) : Set ℝ :=
  {s | s ∈ Set.Icc (0 : ℝ) 1 ∧ ∃ a b, Valid a ∧ Valid b ∧
    ∀ e, p e * a (f e) * b (g e) = s * q e}

def value (f : E → I) (g : E → J) (q p : E → ℝ) := sSup (feasible f g q p)

theorem zero_feasible : 0 ∈ feasible f g q p :=
  ⟨by simp, fun _ => 0, fun _ => 0, fun _ => by simp, fun _ => by simp, by simp⟩

theorem feasible_swap :
    feasible g f q p = feasible f g q p := by
  ext s
  constructor <;> rintro ⟨hs,a,b,ha,hb,h⟩ <;> refine ⟨hs,b,a,hb,ha,fun e => ?_⟩ <;>
    rw [mul_right_comm, h]


theorem feasible_compact (f : E → I) (g : E → J) (q p : E → ℝ) :
    IsCompact (feasible f g q p) := by
  let X := ℝ × (I → ℝ) × (J → ℝ)
  let C : Set X := Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0:I → ℝ) 1 ×ˢ Set.Icc (0:J → ℝ) 1
  let D : Set X := {x | ∀ e, p e * x.2.1 (f e) * x.2.2 (g e) = x.1 * q e}
  have hc : IsCompact C := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hd : IsClosed D := by
    unfold D
    rw [Set.ofPred_forall]
    apply isClosed_iInter
    intro e
    apply isClosed_eq
    · exact (continuous_const.mul ((continuous_apply _).comp continuous_snd.fst)).mul
        ((continuous_apply _).comp continuous_snd.snd)
    · exact continuous_fst.mul continuous_const
  have he : feasible f g q p = Prod.fst '' (C ∩ D) := by
    ext s
    constructor
    · rintro ⟨hs,a,b,ha,hb,h⟩
      exact ⟨(s,a,b), ⟨⟨hs, ⟨fun i => (ha i).1, fun i => (ha i).2⟩,
        ⟨fun j => (hb j).1, fun j => (hb j).2⟩⟩, h⟩, rfl⟩
    · rintro ⟨⟨s,a,b⟩, ⟨⟨hs, ha, hb⟩, h⟩, rfl⟩
      exact ⟨hs,a,b,fun i => ⟨ha.1 i, ha.2 i⟩,fun j => ⟨hb.1 j, hb.2 j⟩,h⟩
  rw [he]
  exact (hc.inter_right hd).image continuous_fst

theorem optimum (f : E → I) (g : E → J) (q p : E → ℝ) :
    IsGreatest (feasible f g q p) (value f g q p) := by
  have h := feasible_compact f g q p
  exact ⟨h.sSup_mem ⟨0,zero_feasible⟩,fun _ hs => le_csSup h.bddAbove hs⟩

theorem value_self (f : E → I) (g : E → J) (q : E → ℝ) :
    value f g q q = 1 :=
  le_antisymm (optimum f g q q).1.1.2 ((optimum f g q q).2
    ⟨by simp,fun _ => 1,fun _ => 1,fun _ => by simp,fun _ => by simp,by simp⟩)

/-- Under a compatible change of the left marginal, the right test alone
still gives the target conditional law within each row of positive target mass. -/
theorem compatible_right (hp : ∀ e, 0 ≤ p e)
    (hpr : SameConditional f p r) (hs : s ∈ feasible f g q p) :
    ∃ b, Valid b ∧ (∀ e, s * q e ≤ p e * b (g e)) ∧
      SameConditional f (fun e => r e * b (g e)) q := by
  obtain ⟨hs,a,b,ha,hb,h⟩ := hs
  rcases hs.1.eq_or_lt with h0 | hs'
  · subst s
    exact ⟨fun _ => 0,fun _ => by simp,by simp,by simp [SameConditional]⟩
  refine ⟨b,hb,fun e => ?_,?_⟩
  · rw [← h]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (hp e) (ha _).2) (hb _).1
  intro e d hed
  by_cases hz : q e = 0 ∧ q d = 0
  · simp [hz.1,hz.2]
  have hn (i : E) (hi : q i ≠ 0) : p i ≠ 0 ∧ a (f i) ≠ 0 := by
    have H := (h i).trans_ne (mul_ne_zero hs'.ne' hi)
    exact ⟨left_ne_zero_of_mul (left_ne_zero_of_mul H),right_ne_zero_of_mul (left_ne_zero_of_mul H)⟩
  have eq (i j : E) (hij : f i = f j) (hi : q i ≠ 0) :
      r i * b (g i) * q j = r j * b (g j) * q i := by
    apply mul_left_cancel₀ (mul_ne_zero hs'.ne' (hn i hi).1)
    have hj := h j
    rw [← hij] at hj
    calc
      _ = p i * r i * b (g i) * (s * q j) := by ring
      _ = (p j * r i) * b (g j) * (p i * a (f i) * b (g i)) := by rw [← hj]; ring
      _ = _ := by rw [← hpr i j hij,h]; ring
  by_cases he : q e = 0
  · exact (eq d e hed.symm (fun hd => hz ⟨he,hd⟩)).symm
  exact eq e d hed he

/-- A row thinning exists as soon as the desired mass is dominated and
the conditional probabilities agree. Zero target rows can be discarded. -/
theorem row_thinning (hq : ∀ e, 0 ≤ q e) (hs : 0 ≤ s)
    (h : SameConditional f r q) (hle : ∀ e, s*q e ≤ r e) :
    ∃ a, Valid a ∧ ∀ e, r e * a (f e) = s * q e := by
  classical
  rcases hs.eq_or_lt with h0 | hs'
  · subst s
    exact ⟨fun _ => 0,fun _ => by simp,by simp⟩
  have row (i : I) : ∃ x ∈ Set.Icc (0:ℝ) 1, ∀ e, f e = i → r e * x = s * q e := by
    by_cases H : ∃ d, f d = i ∧ 0 < q d
    · obtain ⟨d,rfl,hd⟩ := H
      have hr := (mul_pos hs' hd).trans_le (hle d)
      refine ⟨s * q d / r d, ⟨div_nonneg (mul_pos hs' hd).le hr.le,
        (div_le_one hr).mpr (hle d)⟩,fun e he => ?_⟩
      rw [← mul_div_assoc, div_eq_iff hr.ne']
      linear_combination s * h e d he
    refine ⟨0,by simp, fun e he => ?_⟩
    have hz := (hq e).eq_or_lt.resolve_right (fun hh => H ⟨e,he,hh⟩)
    rw [← hz, mul_zero, mul_zero]
  choose a ha h' using row
  exact ⟨a,ha,fun e => h' _ e rfl⟩

/-- The coordinatewise maximum of two right tests suffices for the mixture.
Only the left test needs adjustment after this choice. -/
theorem feasible_mix {u : ℝ} (hp : ∀ e, 0 ≤ p e) (hr : ∀ e, 0 ≤ r e)
    (hq : ∀ e, 0 ≤ q e) (hpr : SameConditional f p r)
    (hs : s ∈ feasible f g q p) (ht : t ∈ feasible f g q r) (hu : u ∈ Set.Icc (0:ℝ) 1) :
    u*s + (1-u)*t ∈ feasible f g q (fun e => u*p e + (1-u)*r e) := by
  let w := fun e => u*p e + (1-u)*r e
  have hv := sub_nonneg.mpr hu.2
  have hw (e) : 0 ≤ w e := add_nonneg (mul_nonneg hu.1 (hp _)) (mul_nonneg hv (hr _))
  have hpw : SameConditional f p w := by
    intro e d h
    unfold w
    linear_combination (1-u) * hpr e d h
  have hrw : SameConditional f r w := by
    intro e d h
    unfold w
    linear_combination -u * hpr e d h
  obtain ⟨b,hb,hbp,hbw⟩ := compatible_right hp hpw hs
  obtain ⟨c,hc,hcr,hcw⟩ := compatible_right hr hrw ht
  let d := fun j => max (b j) (c j)
  have hd : Valid d := fun j =>
    ⟨le_max_of_le_left (hb j).1,max_le (hb j).2 (hc j).2⟩
  have hcond : SameConditional f (fun e => w e * d (g e)) q := by
    intro e i h
    dsimp only [d]
    specialize hbw e i h
    specialize hcw e i h
    dsimp only at hbw hcw
    rw [mul_max_of_nonneg _ _ (hw e), mul_max_of_nonneg _ _ (hw i),
      max_mul_of_nonneg _ _ (hq i), max_mul_of_nonneg _ _ (hq e), hbw, hcw]
  have hle (e) : (u*s + (1-u)*t)*q e ≤ w e * d (g e) := by
    have h₁ := (hbp e).trans (mul_le_mul_of_nonneg_left (le_max_left _ (c (g e))) (hp e))
    have h₂ := (hcr e).trans (mul_le_mul_of_nonneg_left (le_max_right (b (g e)) _) (hr e))
    unfold w d
    rw [add_mul, add_mul, mul_assoc, mul_assoc (1-u), mul_assoc u, mul_assoc (1-u)]
    exact add_le_add (mul_le_mul_of_nonneg_left h₁ hu.1) (mul_le_mul_of_nonneg_left h₂ hv)
  have h0 := add_nonneg (mul_nonneg hu.1 hs.1.1) (mul_nonneg hv ht.1.1)
  have h1 : u*s + (1-u)*t ≤ 1 := by
    linarith [mul_le_of_le_one_right hu.1 hs.1.2,mul_le_of_le_one_right hv ht.1.2]
  obtain ⟨a,ha,he⟩ := row_thinning hq h0 hcond hle
  exact ⟨⟨h0,h1⟩,a,d,ha,hd, fun e => by rw [mul_right_comm]; exact he e⟩

variable [Fintype E]

theorem value_left (f : E → I) (g : E → J) (hq : q ∈ laws E) :
    MarginalConcave f (value f g q) :=
  fun _ hp _ hr hpr _ ht => (optimum _ _ _ _).2
    (feasible_mix hp.1 hr.1 hq.1 hpr (optimum _ _ _ _).1 (optimum _ _ _ _).1 ht)

theorem value_right (f : E → I) (g : E → J) (hq : q ∈ laws E) :
    MarginalConcave g (value f g q) := by
  have he : value f g q = value g f q := by
    funext w
    rw [value, value, feasible_swap]
  rw [he]
  exact value_left _ _ hq

def normalized (f : E → I) (g : E → J) (q : E → ℝ) : Set ((E → ℝ) → ℝ) :=
  {F | (∀ w ∈ laws E, 0 ≤ F w) ∧ MarginalConcave f F ∧ MarginalConcave g F ∧ F q = 1}

theorem value_normalized (f : E → I) (g : E → J) (hq : q ∈ laws E) :
    value f g q ∈ normalized f g q :=
  ⟨fun w _ => (optimum f g q w).1.1.1, value_left f g hq, value_right f g hq,
    value_self f g q⟩

theorem value_transfer (hp : p ∈ laws E) (hq : q ∈ laws E) {F : (E → ℝ) → ℝ}
    (hF : ∀ w ∈ laws E, 0 ≤ F w) (hf : MarginalConcave f F) (hg : MarginalConcave g F) :
    value f g q p * F q ≤ F p := by
  obtain ⟨hs,a,b,ha,hb,h⟩ := (optimum f g q p).1
  rcases hs.1.eq_or_lt with h0 | ht
  · rw [← h0, zero_mul]
    exact hF _ hp
  exact two_tests hp ha hb hq ht h hF hf hg

/-- One and the same normalized function realizes the minimum at every source. -/
theorem variational (f : E → I) (g : E → J) (hp : p ∈ laws E) (hq : q ∈ laws E) :
    IsLeast ((fun F : (E → ℝ) → ℝ => F p) '' normalized f g q) (value f g q p) := by
  refine ⟨⟨_,value_normalized f g hq,rfl⟩,?_⟩
  rintro _ ⟨F,⟨hF,hf,hg,h1⟩,rfl⟩
  simpa only [h1,mul_one] using value_transfer hp hq hF hf hg

open scoped Classical
theorem Corner.variational {G : I → J → Prop} [Fintype I] [Fintype J] (c : Corner G)
    {w : Edge G → ℝ} (hp : w ∈ laws (Edge G))
    (hm : IsMaxOn (score row col) (laws (Edge G)) w) :
    IsLeast ((fun F : (Edge G → ℝ) → ℝ => F w) '' normalized row col c.target) (c.best w) := by
  have eq : value row col c.target w = c.best w := by
    apply le_antisymm
    · obtain ⟨hs,a,b,ha,hb,h⟩ := (optimum row col c.target w).1
      rcases hs.1.eq_or_lt with h0 | ht
      · rw [← h0]
        exact (c.best_attainable hp hm).1.le
      exact c.best_bound hp hm ⟨ht,a,b,ha,hb,h⟩
    · obtain ⟨hs,a,b,ha,hb,h⟩ := c.best_attainable hp hm
      exact (optimum row col c.target w).2
        ⟨⟨hs.le,(c.attainable_mass hp (c.best_attainable hp hm)).1⟩,a,b,ha,hb,h⟩
  rw [← eq]
  exact ATG.B.variational _ _ hp c.target_mem

/-- If deterministic tests succeed, every target edge is already kept at
full mass. Even randomized tests cannot improve the probability. -/
theorem deterministic_value (hp : p ∈ laws E) (hq : q ∈ laws E)
    {a : I → ℝ} {b : J → ℝ} (ha : ∀ i, a i = 0 ∨ a i = 1)
    (hb : ∀ j, b j = 0 ∨ b j = 1) (hs : 0 < s)
    (h : ∀ e, p e * a (f e) * b (g e) = s * q e) :
    value f g q p = s := by
  have hA : Valid a := by
    intro i
    rcases ha i with h0|h1 <;> simp [*]
  have hB : Valid b := by
    intro i
    rcases hb i with h0|h1 <;> simp [*]
  have le {c : I → ℝ} {d : J → ℝ} (hc : Valid c) (hd : Valid d) (i : E) :
      p i * c (f i) * d (g i) ≤ p i :=
    (mul_le_of_le_one_right (mul_nonneg (hp.1 i) (hc _).1) (hd _).2).trans
      (mul_le_of_le_one_right (hp.1 i) (hc _).2)
  apply le_antisymm
  · obtain ⟨_,c,d,hc,hd,he⟩ := (optimum f g q p).1
    have hex : ∃ e, 0 < q e := by
      by_contra! h0
      have hq0 := sum_nonpos (s := univ) (fun e _ => h0 e)
      rw [hq.2] at hq0
      exact one_pos.not_ge hq0
    obtain ⟨e,heq⟩ := hex
    have hm : p e = s * q e := by
      have hh := h e
      have hpos := mul_pos hs heq
      rcases ha (f e) with h0|h1 <;> rcases hb (g e) with h2|h3 <;>
        simp only [*,mul_zero,mul_one] at hh <;> linarith
    apply le_of_mul_le_mul_right _ heq
    rw [← he,← hm]
    exact le hc hd e
  · refine (optimum f g q p).2 ⟨⟨hs.le,?_⟩,a,b,hA,hB,h⟩
    calc
      s = ∑ e, p e * a (f e) * b (g e) := by simp only [h, ← mul_sum, hq.2, mul_one]
      _ ≤ ∑ e, p e := sum_le_sum fun e _ => le hA hB e
      _ = 1 := hp.2

/-- A finite tree may first split a law into two laws compatible on
one side. Each leaf uses its own tests for the same fixed target. -/
inductive SelectionTree (f : E → I) (g : E → J) (q : E → ℝ) : (E → ℝ) → ℝ → Prop where
  | leaf {p : E → ℝ} {s : ℝ} : s ∈ feasible f g q p → SelectionTree f g q p s
  | split {p r : E → ℝ} {s t u : ℝ} (hp : p ∈ laws E) (hr : r ∈ laws E)
      (hc : SameConditional f p r ∨ SameConditional g p r)
      (hu : u ∈ Set.Icc (0:ℝ) 1) (left : SelectionTree f g q p s) (right : SelectionTree f g q r t) :
      SelectionTree f g q (fun e => u*p e + (1-u)*r e) (u*s + (1-u)*t)

theorem tree_iff (hq : q ∈ laws E) : SelectionTree f g q p s ↔ s ∈ feasible f g q p := by
  refine ⟨fun h => ?_,SelectionTree.leaf⟩
  induction h with
  | leaf h => exact h
  | split hp hr hc hu _ _ hs ht =>
    rcases hc with h|h
    · exact feasible_mix hp.1 hr.1 hq.1 h hs ht hu
    rw [← feasible_swap] at hs ht ⊢
    exact feasible_mix hp.1 hr.1 hq.1 h hs ht hu

/-- A probability interpretation of the cross-product condition. -/
theorem equal_conditionals [Fintype I] (hp : p ∈ laws E) (hr : r ∈ laws E) :
    SameConditional f p r ↔
      ∀ i, 0 < marginal f p i → 0 < marginal f r i →
        ∀ e, f e = i → p e / marginal f p i = r e / marginal f r i := by
  classical
  constructor
  · intro h i hi hi' e he
    rw [div_eq_div_iff hi.ne' hi'.ne']
    unfold marginal
    rw [mul_sum,mul_sum]
    apply sum_congr rfl
    intro d _
    split
    · rename_i hd
      rw [h e d (he.trans hd.symm),mul_comm]
    simp
  intro h e d hed
  have hp' := le_marginal f hp e
  have hp'' := le_marginal f hp d
  have hr' := le_marginal f hr e
  have hr'' := le_marginal f hr d
  rw [← hed] at hp'' hr''
  by_cases h1 : 0 < marginal f p (f e)
  · by_cases h2 : 0 < marginal f r (f e)
    · have h3 := (div_eq_div_iff h1.ne' h2.ne').mp (h _ h1 h2 e rfl)
      have h4 := (div_eq_div_iff h1.ne' h2.ne').mp (h _ h1 h2 d hed.symm)
      apply mul_right_cancel₀ h2.ne'
      linear_combination r d * h3 - r e * h4
    rw [show r e = 0 by linarith [hr.1 e],show r d = 0 by linarith [hr.1 d],mul_zero,mul_zero]
  rw [show p e = 0 by linarith [hp.1 e],show p d = 0 by linarith [hp.1 d],zero_mul,zero_mul]

theorem score_record [Fintype I] [Fintype J] (f : E → I) (g : E → J) (p : E → ℝ) :
    score f g p = (3/2) * ((entropy (marginal f p) + entropy (marginal g p) +
      entropy (marginal id p)) / 3) := by
  have he : marginal id p = p := by ext e; simp [marginal]
  rw [he,score]
  ring

end ATG.B
