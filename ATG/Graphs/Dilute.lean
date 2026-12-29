module

public import ATG.Graphs.Rare

/-! Independent erasure of the first observation. In the corrected
concavity inequality the second marginal remains fixed. -/

@[expose] public section
noncomputable section
namespace ATG.Graphs

open ATG.A ATG.Types Filter Topology Real Finset Equiv
open scoped Classical

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J] {p q : A → ℝ}
  {f : Evaluation} {u : ℝ}

theorem deficit_blend (hf : Both f) (x : A → I) (y : A → J)
    (hp : p ∈ laws A) (hq : q ∈ laws A) (h : marginal y p = marginal y q)
    (hu : 0 ≤ u) (hu' : u ≤ 1) :
    deficit f x y (u • p + (1-u) • q) ≤
      u * deficit f x y p + (1-u) * deficit f x y q := by
  have hm : marginal y (u • p + (1-u) • q) = marginal y p := by
    rw [marginal_blend,← h,← add_smul,add_sub_cancel,one_smul]
  have hh := (corrected_concave hf.1.1 hf.1.2 x y).2 hp hq hu (sub_nonneg.mpr hu') (by ring)
  simp only [smul_eq_mul,corrected,hm,← h] at hh
  simp only [deficit,hm,← h]
  linarith

theorem constant_deficit (hf : Both f) (x : A → I) (y : A → J) (hp : p ∈ laws A)
    (hx : ∀ a b, x a = x b) : deficit f x y p = 0 := by
  have he : entropy (marginal x p) = 0 := by
    have h (a : A) : marginal x p (x a) = 1 := by
      unfold marginal
      exact (sum_congr rfl fun i _ => ite_eq_left_iff.mpr (fun h => (h (hx i a)).elim)).trans hp.2
    simp [entropy_observe,h]
  have h₁ : entropy (marginal (pair x y) p) = entropy (marginal y p) :=
    observe_congr p (fun a b => by simp [pair,hx a b])
  have hi : information x y p = 0 := by rw [information,he,h₁,zero_add,sub_self]
  have hh := gain_nonneg hf x y hp
  rw [gain,hi,zero_div] at hh
  exact le_antisymm (by linarith) (deficit_nonneg hf x y hp)

def liftedLaw (x : A → I) (y : A → J) (p : A → ℝ) :=
  marginal (pair (some ∘ x) y) p

def erasedLaw (I : Type) (y : A → J) (p : A → ℝ) :=
  marginal (pair (fun _ => (none : Option I)) y) p

def dilute (x : A → I) (y : A → J) (p : A → ℝ) (u : ℝ) :=
  u • liftedLaw x y p + (1-u) • erasedLaw I y p

theorem dilute_law (x : A → I) (y : A → J) (hp : p ∈ laws A)
    (hu : 0 ≤ u) (hu' : u ≤ 1) : dilute x y p u ∈ laws (Option I × J) :=
  convex_laws _ (marginal_mem _ hp) (marginal_mem _ hp) hu (sub_nonneg.mpr hu') (by ring)

theorem dilute_right (x : A → I) (y : A → J) (p : A → ℝ) (u : ℝ) :
    marginal Prod.snd (dilute x y p u) = marginal y p := by
  rw [dilute,liftedLaw,erasedLaw,marginal_blend,← push_twice,← push_twice]
  change u • marginal y p + (1-u) • marginal y p = _
  rw [← add_smul,add_sub_cancel,one_smul]

theorem dilute_bound (hf : Both f) (x : A → I) (y : A → J) (hp : p ∈ laws A)
    (hu : 0 ≤ u) (hu' : u ≤ 1) :
    deficit f Prod.fst Prod.snd (dilute x y p u) ≤ u * deficit f x y p := by
  have he : marginal Prod.snd (liftedLaw x y p) = marginal Prod.snd (erasedLaw I y p) := by
    rw [liftedLaw,erasedLaw,← push_twice,← push_twice]
    rfl
  apply (deficit_blend hf _ _ (marginal_mem _ hp) (marginal_mem _ hp) he hu hu').trans_eq
  rw [deficit_push hf.1.1 hf.1.2 _ _ _ hp,
    deficit_push hf.1.1 hf.1.2 _ _ _ hp]
  change u * deficit f (some ∘ x) y p + (1-u)*deficit f (fun _ => (none : Option I)) y p = _
  rw [constant_deficit hf (fun _ => (none : Option I)) y hp (fun _ _ => rfl),mul_zero,add_zero]
  exact congrArg (u * ·) (deficit_congr hf.1.1 hf.1.2 hp
    (fun _ _ => Option.some.injEq _ _ |>.to_iff) (fun _ _ => Iff.rfl))


def eraseMass (u : ℝ) (q : I → ℝ) : Option I → ℝ
  | none => 1-u
  | some i => u * q i

theorem dilute_left (x : A → I) (y : A → J) (hp : p ∈ laws A) (u : ℝ) :
    marginal Prod.fst (dilute x y p u) = eraseMass u (marginal x p) := by
  rw [dilute,liftedLaw,erasedLaw,marginal_blend,← push_twice,← push_twice]
  funext i
  cases i <;> simp [eraseMass,marginal,pair,hp.2]

omit [Fintype I] in
def isRow (i : I) (j : Option I) : Bool := decide (j = some i)

omit [Fintype I] in
theorem rows_joint (i j : Option I) :
    (fun k => isRow k i) = (fun k => isRow k j) ↔ i = j := by
  refine ⟨fun h => ?_,fun h => by rw [h]⟩
  cases i with
  | none =>
    cases j with
    | none => rfl
    | some j => simpa [isRow] using congrFun h j
  | some i => symm; simpa [isRow] using congrFun h i

theorem bool_mass {d : A → Bool} (hp : p ∈ laws A) {v : ℝ}
    (h : marginal d p true = v) : marginal d p = coin v := by
  have hs := (marginal_mem d hp).2
  rw [Fintype.sum_bool,h] at hs
  funext i
  cases i <;> simp [coin,h]
  linarith

theorem dilute_row (x : A → I) (y : A → J) (hp : p ∈ laws A)
    (hu : 0 ≤ u) (hu' : u ≤ 1) (i : I) :
    marginal (isRow i ∘ Prod.fst) (dilute x y p u) = coin (u*marginal x p i) := by
  apply bool_mass (dilute_law x y hp hu hu')
  rw [push_twice,dilute_left x y hp,marginal,sum_eq_single (some i)]
  · simp [isRow,eraseMass]
  · intro k _ he
    simp [isRow,he]
  · simp

theorem row_joint_entropy (x : A → I) (y : A → J) (hp : p ∈ laws A) (u : ℝ) :
    entropy (marginal (fun a i => isRow i a.1) (dilute x y p u)) =
      entropy (eraseMass u (marginal x p)) := by
  rw [← dilute_left x y hp u]
  exact observe_congr _ (fun a b => rows_joint a.1 b.1)


theorem correlation_bound {q : I → ℝ} (hq : q ∈ laws I)
    (hu : 0 ≤ u) (hu' : u < 1) :
    (∑ i, entropy (coin (u*q i))) - entropy (eraseMass u q) ≤ u^2 := by
  have hs : ∀ i, -(1-u*q i)*log (1-u*q i) ≤ u*q i := by
    intro i
    have ht := mul_le_of_le_one_right hu (law_le_one hq i)
    have hv := sub_pos.mpr (ht.trans_lt hu')
    have hh := (le_div_iff₀ hv).mp (neg_log_le hv)
    linarith
  have ht := sum_le_sum (s:=univ) (fun i _ => hs i)
  rw [← mul_sum,hq.2,mul_one] at ht
  have hv := sub_pos.mpr hu'
  have hw := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hv) hv.le
  have h : (∑ i, entropy (coin (u*q i))) - entropy (eraseMass u q) =
      (∑ i, -(1-u*q i)*log (1-u*q i)) + (1-u)*log (1-u) := by
    simp only [entropy_eq,Fintype.sum_bool,Fintype.sum_option,coin,eraseMass,ite_true,
      Bool.false_eq_true,ite_false,sum_neg_distrib,sum_add_distrib,neg_mul]
    ring
  rw [h]
  linarith

theorem dilute_match [Nonempty I] (hf : Both f) (x : A → I) (y : A → J) (hp : p ∈ laws A)
    (hu : 0 ≤ u) (hu' : u < 1) :
    (∑ i, deficit f (isRow i ∘ Prod.fst) Prod.snd (dilute x y p u)) ≤
      u * deficit f x y p + u^2/2 := by
  have h := dilute_law x y hp hu hu'.le
  have hs := deficit_match hf (fun i => isRow i ∘ Prod.fst) Prod.snd h
  have he := deficit_congr hf.1.1 hf.1.2 (x:=fun a i => isRow i a.1) (u:=Prod.fst)
    (y:=Prod.snd) (v:=Prod.snd) h (fun a b => rows_joint a.1 b.1) (fun _ _ => Iff.rfl)
  simp only [dilute_row x y hp hu hu'.le] at hs
  simp only [Function.comp_apply] at hs
  rw [he,row_joint_entropy x y hp] at hs
  linarith only [hs,correlation_bound (marginal_mem x hp) hu hu',dilute_bound hf x y hp hu hu'.le]

end ATG.Graphs
