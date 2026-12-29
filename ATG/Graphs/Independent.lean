module

public import ATG.Graphs.Rectangle

/-! Price and score scale in the same way under independent powers. -/

@[expose] public section
noncomputable section
namespace ATG.Graphs

open ATG.Types ATG.A Real Finset
open scoped Classical

variable {E I J T : Type} [Fintype E] [Fintype T] [DecidableEq T] {p : E → ℝ}

def independent (T : Type) [Fintype T] (p : E → ℝ) (w : T → E) : ℝ :=
  ∏ t, p (w t)

theorem independent_law (T : Type) [Fintype T] [DecidableEq T] (hp : p ∈ laws E) :
    independent T p ∈ laws (T → E) := by
  refine ⟨fun w => prod_nonneg fun _ _ => hp.1 _,?_⟩
  rw [show (∑ w, independent T p w) = ∏ _ : T, ∑ e, p e from
    (Fintype.prod_sum (fun (_ : T) (e : E) => p e)).symm]
  simp [hp.2]

def observed (T : Type) (x : E → I) (w : T → E) := x ∘ w

theorem independent_push (T : Type) [Fintype T] [DecidableEq T] (x : E → I) (p : E → ℝ) :
    marginal (observed T x) (independent T p) = independent T (marginal x p) := by
  funext u
  unfold marginal independent
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro w _
  by_cases he : observed T x w = u
  · subst u
    simp [observed]
  obtain ⟨t,ht⟩ := Function.ne_iff.mp he
  rw [ite_eq_right he]
  exact (prod_eq_zero (mem_univ t) (ite_eq_right ht)).symm

theorem independent_term (T : Type) [Fintype T] [DecidableEq T]
    (hp : p ∈ laws E) (t : T) (g : E → ℝ) :
    (∑ w, independent T p w * g (w t)) = ∑ e, p e * g e := by
  let u := fun a e => p e * if a = t then g e else 1
  have he (w : T → E) : independent T p w * g (w t) = ∏ a, u a (w a) := by
    simp only [u,independent,prod_mul_distrib]
    simp
  simp only [he]
  rw [← Fintype.prod_sum u]
  exact (prod_eq_single t (fun a _ h => by simp [u,h,hp.2]) (by simp)).trans (by simp [u])

theorem independent_entropy (T : Type) [Fintype T] [DecidableEq T] (hp : p ∈ laws E) :
    entropy (independent T p) = Fintype.card T * entropy p := by
  have he (w : T → E) : independent T p w * log (independent T p w) =
      ∑ t, independent T p w * log (p (w t)) := by
    rw [← mul_sum]
    by_cases hz : independent T p w = 0
    · rw [hz,zero_mul,zero_mul]
    exact congrArg (_ * ·) (log_prod (prod_ne_zero_iff.mp hz))
  rw [entropy_eq,entropy_eq]
  simp only [he]
  rw [sum_comm]
  have ht (t : T) := independent_term T hp t (fun e => log (p e))
  simp [ht]

variable [Fintype I] [Fintype J]

theorem independent_score (T : Type) [Fintype T] [DecidableEq T] (hp : p ∈ laws E)
    (x : E → I) (y : E → J) :
    score (observed T x) (observed T y) (independent T p) = Fintype.card T * score x y p := by
  rw [score,independent_push,independent_push,independent_entropy T hp,
    independent_entropy T (marginal_mem x hp),independent_entropy T (marginal_mem y hp),score]
  ring

omit [Fintype E] [Fintype I] [Fintype J] in
theorem independent_simple (T : Type) {x : E → I} {y : E → J} (h : Function.Injective (pair x y)) :
    Function.Injective (pair (observed T x) (observed T y)) := by
  intro a b he
  funext t
  apply h
  exact Prod.ext (congrFun (congrArg Prod.fst he) t) (congrFun (congrArg Prod.snd he) t)

end ATG.Graphs
