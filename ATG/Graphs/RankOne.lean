module

public import ATG.Graphs.Common
public import ATG.Graphs.Obstruction

/-! The absence of an obstructing minor forces the normalized rows to agree along the whole component. -/

@[expose] public section
noncomputable section
namespace ATG.Graphs

open ATG.A ATG.Types Filter Topology Real Finset Equiv
open scoped Classical

open Relation
attribute [local instance] componentFinite

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J] {p : A → ℝ}
  {x : A → I} {y : A → J}

theorem shared_column {u : I × J → ℝ} (hp : u ∈ laws (I × J)) (h : ¬Obstruction u)
    {i k : I} {j : J} (hi : 0 < u (i,j)) (hk : 0 < u (k,j)) (l : J) :
    u (i,j) * u (k,l) = u (i,l) * u (k,j) := by
  have aux (i k : I) (hi : 0 < u (i,j)) (hk : 0 < u (k,j)) :
      u (i,l) * u (k,j) ≤ u (i,j) * u (k,l) := by
    by_contra! ht
    have hh := pos_of_mul_pos_left ((mul_nonneg hi.le (hp.1 _)).trans_lt ht) hk.le
    exact h ⟨i,k,j,l,hi,hh,hk,ht⟩
  exact le_antisymm (by simpa [mul_comm] using aux k i hk hi) (aux i k hi hk)

def rowLaw (x : A → I) (y : A → J) (p : A → ℝ) (a : A) (j : J) :=
  marginal (pair x y) p (x a,j) / marginal x p (x a)

theorem common_row (hp : p ∈ laws A) (h : ∀ a, 0 < p a)
    (ho : ¬Obstruction (marginal (pair x y) p)) {a b : A}
    (ha : component x y a = component x y b) :
    rowLaw x y p a = rowLaw x y p b := by
  have he : EqvGen (touch x y) a b := Quotient.exact ha
  clear ha
  induction he with
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ig => exact ih.trans ig
  | rel a b htouch =>
    funext l
    unfold rowLaw
    rcases htouch with h₁|h₂
    · rw [h₁]
    let u := marginal (pair x y) p
    have hi : 0 < u (x a,y a) := (h a).trans_le (le_marginal _ hp a)
    have hk : 0 < u (x b,y a) := by
      rw [h₂]
      exact (h b).trans_le (le_marginal _ hp b)
    have ht := shared_column (marginal_mem _ hp) ho hi hk
    have hs := sum_congr (s₁:=univ) rfl (fun j _ => ht j)
    rw [← mul_sum,← sum_mul,row_pair_sum,row_pair_sum] at hs
    have hx := (h a).trans_le (le_marginal x hp a)
    have hy := (h b).trans_le (le_marginal x hp b)
    rw [div_eq_div_iff hx.ne' hy.ne']
    apply mul_left_cancel₀ hi.ne'
    change u (x a,y a) * (u (x a,l) * _) = u (x a,y a) * (u (x b,l) * _)
    unfold u
    rw [mul_left_comm,hs,← mul_assoc (marginal (pair x y) p (x a,y a)),ht l]
    ring

def ComponentProduct (x : A → I) (y : A → J) (p : A → ℝ) : Prop :=
  ∀ w : Component x y, ∀ i j, let q := branch (component x y) p w
    marginal (pair x y) q (i,j) = marginal x q i * marginal y q j

theorem rank_one (hp : p ∈ laws A) (h : ∀ a, 0 < p a)
    (ho : ¬Obstruction (marginal (pair x y) p)) : ComponentProduct x y p := by
  intro w
  let c := component x y
  let q := branch c p w
  obtain ⟨⟨b,hb⟩⟩ := component_inhabited w
  have hw := component_mass hp h x y w
  have hq : q ∈ laws A := branch_law hp c w hw
  have hc (i : I) (j : J) : marginal (pair x y) q (i,j) = marginal x q i * rowLaw x y p b j := by
    by_cases hi : ∃ a, x a = i ∧ c a = w
    · obtain ⟨a,rfl,ha⟩ := hi
      rw [← common_row hp h ho (ha.trans hb.symm)]
      have hr : marginal x q (x a) = marginal x p (x a) / marginal c p w := by
        rw [marginal,marginal,sum_div]
        apply sum_congr rfl
        intro e _
        by_cases he : x e = x a
        · have h' : c e = w := (same_component (y:=y) (Or.inl he)).trans ha
          simp [he,q,branch,h']
        simp [he]
      have hs : marginal (pair x y) q (x a,j) = marginal (pair x y) p (x a,j) / marginal c p w := by
        rw [marginal,marginal,sum_div]
        apply sum_congr rfl
        intro e _
        by_cases he : pair x y e = (x a,j)
        · have h' : c e = w := (same_component (x:=x) (y:=y)
            (Or.inl (congrArg Prod.fst he))).trans ha
          simp [he,q,branch,h']
        simp [he]
      rw [hs,hr,rowLaw]
      have hx := (h a).trans_le (le_marginal x hp a)
      field_simp
    push Not at hi
    have he : marginal x q i = 0 := by
      apply sum_eq_zero
      intro e _
      by_cases he : x e = i
      · simp [he,q,branch,hi e he]
      simp [he]
    rw [he,zero_mul]
    apply sum_eq_zero
    intro e _
    by_cases he : x e = i
    · simp [pair,q,branch,hi e he]
    simp [pair,he]
  intro i j
  have hj : marginal y q j = rowLaw x y p b j := by
    rw [← row_pair_sum y x q j]
    have he (i) : marginal (pair y x) q (j,i) = marginal (pair x y) q (i,j) := by
      simp [pair,marginal,and_comm]
    simp only [he,hc,← sum_mul,(marginal_mem x hq).2,one_mul]
  change marginal (pair x y) q (i,j) = marginal x q i * marginal y q j
  rw [hj,hc]

end ATG.Graphs
