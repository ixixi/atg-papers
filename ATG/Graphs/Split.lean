module

public import ATG.Graphs.Conditional

/-! Refining the right event into an OR of independent bits
conditional on the left observation. -/

@[expose] public section
noncomputable section
namespace ATG.Graphs

open ATG.A ATG.Types ATG.B.Cycle Filter Topology Real Finset Equiv
open scoped Classical

variable {x y b : ℝ} {f : Evaluation} {T : Type} [Fintype T]

def coin (b : ℝ) (i : Bool) : ℝ := if i then b else 1-b

theorem coin_law (hb : 0 ≤ b) (hb' : b ≤ 1) : coin b ∈ laws Bool := by
  constructor
  · intro i
    cases i <;> simp [coin,hb,hb']
  simp [coin]

def splitChannel (b : ℝ) (i : Bool) := coin (if i then 0 else b)

theorem split_channel (hb : 0 ≤ b) (hb' : b ≤ 1) (i : Bool) :
    splitChannel b i ∈ laws Bool := by
  cases i
  · exact coin_law hb hb'
  exact coin_law le_rfl zero_le_one

def splitLaw (T : Type) [Fintype T] (x b : ℝ) :=
  jointLaw (coin x) (independent T ∘ splitChannel b)

def orBit (w : T → Bool) := decide (w ≠ fun _ => false)

theorem split_three (x b : ℝ) :
    jointLaw (coin x) (splitChannel b) = three x ((1-x)*b) := by
  funext ⟨i,j⟩
  cases i <;> cases j <;> simp [jointLaw,splitChannel,coin,three,cell]
  ring

theorem split_zero (T : Type) [Fintype T] (x b : ℝ) (i : Bool) :
    splitLaw T x b (i,fun _ => false) =
      if i then x else (1-x)*(1-b)^Fintype.card T := by
  cases i <;> simp [splitLaw,jointLaw,splitChannel,independent,coin]

theorem split_off {w : T → Bool} (h : w ≠ fun _ => false) (x b : ℝ) :
    splitLaw T x b (true,w) = 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  have he : w i = true := by simpa using hi
  change x * independent T (splitChannel b true) w = 0
  rw [independent,prod_eq_zero (mem_univ i) (by simp [splitChannel,coin,he]),mul_zero]

theorem split_law (T : Type) [Fintype T] (hx : 0 ≤ x) (hx' : x ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1) :
    splitLaw T x b ∈ laws (Bool × (T → Bool)) :=
  joint_law (coin_law hx hx') (fun i => independent_law T (split_channel hb hb' i))

theorem split_marginal (T : Type) [Fintype T] (x : ℝ) (hb : 0 ≤ b) (hb' : b ≤ 1) :
    marginal Prod.fst (splitLaw T x b) = coin x :=
  joint_fst _ (fun i => independent_law T (split_channel hb hb' i))

theorem row_pair_sum {I J : Type} [Fintype I] [Fintype J] {A : Type} [Fintype A]
    (x : A → I) (y : A → J) (p : A → ℝ) (i : I) :
    ∑ j, marginal (pair x y) p (i,j) = marginal x p i := by
  simp only [marginal]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [sum_eq_single (y a)]
  · simp [pair]
  · intro j _ hj
    simp [pair,Ne.symm hj]
  · simp

theorem or_law (T : Type) [Fintype T] (x : ℝ) (hb : 0 ≤ b) (hb' : b ≤ 1) :
    marginal (pair Prod.fst (orBit ∘ Prod.snd)) (splitLaw T x b) =
      three x ((1-x)*(1-(1-b)^Fintype.card T)) := by
  let g := pair Prod.fst (orBit ∘ (Prod.snd : Bool × (T → Bool) → _))
  have h (i : Bool) : marginal g (splitLaw T x b) (i,false) =
      splitLaw T x b (i,fun _ => false) := by
    rw [marginal,sum_eq_single (i,fun _ => false)]
    · simp [g,pair,orBit]
    · rintro ⟨a,w⟩ _ hh
      simp [g,pair,orBit] at *
      exact fun ha hw => False.elim (hh ha hw)
    · simp
  have he (i : Bool) := row_pair_sum Prod.fst (orBit ∘ Prod.snd) (splitLaw T x b) i
  funext ⟨i,j⟩
  have hs : ∑ k, marginal g (splitLaw T x b) (i,k) = coin x i := by
    simpa only [split_marginal T x hb hb'] using he i
  rw [Fintype.sum_bool,h,split_zero] at hs
  change marginal g _ _ = _
  cases j
  · rw [h,split_zero]
    cases i <;> simp [three,cell]
    ring
  cases i <;> simp [coin,three,cell] at hs ⊢ <;> linarith


theorem split_reverse_channel (T : Type) [Fintype T] (hx : 0 < x) (hx' : x ≤ 1)
    (hb : 0 ≤ b) (hb' : b ≤ 1) :
    ∃ c : Bool → Bool → ℝ, splitLaw T x b ∈ channelLaws Prod.snd Prod.fst (c ∘ orBit) := by
  let a := (1-x)*(1-b)^Fintype.card T
  let c := fun i : Bool => coin (if i then 0 else x/(x+a))
  have ha : 0 ≤ a := mul_nonneg (sub_nonneg.mpr hx') (pow_nonneg (sub_nonneg.mpr hb') _)
  have hv : 0 < x+a := by positivity
  refine ⟨c,split_law T hx.le hx' hb hb',fun w i => ?_⟩
  have h (p : Bool × (T → Bool) → ℝ) :
      marginal (pair Prod.snd Prod.fst) p (w,i) = p (i,w) := by
    rw [marginal,sum_eq_single (i,w)]
    · simp [pair]
    · rintro ⟨j,u⟩ _ he
      simp [pair] at *
      grind
    · simp
  have e (p : Bool × (T → Bool) → ℝ) :
      marginal Prod.snd p w = p (true,w) + p (false,w) := by
    rw [marginal,Fintype.sum_prod_type,Fintype.sum_bool]
    congr 1 <;> rw [sum_eq_single w] <;> simp_all
  rw [h,e,Function.comp_apply]
  by_cases hw : w = fun _ => false
  · subst w
    rw [split_zero,split_zero,split_zero]
    cases i <;> simp [orBit,c,coin,← show a = (1-x)*(1-b)^Fintype.card T from rfl]
    all_goals field_simp
    ring
  rw [split_off hw]
  cases i <;> simp [orBit,c,coin,hw,split_off hw]

theorem or_gain [Nonempty T] (hf : Both f) (hx : 0 < x) (hx' : x ≤ 1)
    (hb : 0 ≤ b) (hb' : b ≤ 1) :
    threeGain f x ((1-x)*(1-(1-b)^Fintype.card T)) ≤
      Fintype.card T * threeGain f x ((1-x)*b) := by
  obtain ⟨c,hc⟩ := split_reverse_channel T hx hx' hb hb'
  have h := split_match (T:=T) hf.1.1 hf.1.2 (coin_law hx.le hx') (split_channel hb hb')
  rw [threeGain,threeGain,← or_law T x hb hb',← split_three x b,
    gain_push hf.1.1 hf.1.2 _ _ _ hc.1]
  change gain f Prod.fst (orBit ∘ Prod.snd) _ ≤ _
  rw [← gain_refine_right hf hc]
  exact h

end ATG.Graphs
