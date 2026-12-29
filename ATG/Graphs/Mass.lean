module

public import ATG.Graphs.Minor

/-! Elementary cubic bounds at the maximizing law. -/

@[expose] public section
noncomputable section
namespace ATG.Graphs

open ATG.A ATG.Types Filter Topology Real Finset Equiv
open scoped Classical

open ATG.B

variable {E I J : Type} [Fintype E] [Fintype I]
  {x : E → I} {y : E → J} {p : E → ℝ} {θ : ℝ}

theorem row_cube (x : E → I) (hp : p ∈ laws E)
    (h : ∀ e, p e * marginal x p (x e) * marginal y p (y e) = θ) (z : E) :
    marginal x p (x z) ^ 3 ≤ (tally x (x z):ℝ)^2 * θ := by
  let S := univ.filter fun e => x e = x z
  have hn : S.Nonempty := ⟨z,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  obtain ⟨a,ha,hmax⟩ := exists_max_image S p hn
  have he := sum_le_sum (s:=S) (f:=p) fun e he => hmax e he
  have ht : (S.card:ℝ) = tally x (x z) := by rw [tally,Fintype.card_subtype]
  rw [sum_const,nsmul_eq_mul,ht] at he
  have hm : marginal x p (x z) ≤ tally x (x z) * p a := by
    rw [marginal,← sum_filter]
    exact he
  have hb := (marginal_mem x hp).1 (x z)
  have hc : p a ^ 2 * marginal x p (x z) ≤ θ := by
    rw [← h a,(mem_filter.mp ha).2]
    have hd := mul_le_mul_of_nonneg_left (le_marginal y hp a) (mul_nonneg (hp.1 a) hb)
    linarith only [hd]
  have hu := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb hm 2) hb
  linarith only [hu,mul_le_mul_of_nonneg_left hc (sq_nonneg (tally x (x z) : ℝ))]

theorem largest_mass [Nonempty E] (hp : p ∈ laws E)
    (h : ∀ e, p e * marginal x p (x e) * marginal y p (y e) = θ) :
    1 ≤ (Fintype.card E:ℝ)^3 * θ := by
  obtain ⟨a,_,ha⟩ := exists_max_image univ p univ_nonempty
  have he := sum_le_sum (s:=univ) (f:=p) fun e he => ha e he
  rw [sum_const,nsmul_eq_mul,card_univ,hp.2] at he
  have hu := pow_le_pow_left₀ zero_le_one he 3
  rw [one_pow,mul_pow] at hu
  apply hu.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← h a,show p a ^ 3 = p a * p a * p a by ring]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (le_marginal x hp a) (hp.1 a))
    (le_marginal y hp a) (hp.1 a) (mul_nonneg (hp.1 a) ((marginal_mem x hp).1 _))

def pathDegree (x : E → I) (z a : E) : ℝ := max (tally x (x z):ℝ) (tally x (x a):ℝ)
def pathMass (x : E → I) (p : E → ℝ) (z a : E) := max (marginal x p (x z)) (marginal x p (x a))

omit [Fintype I] in
theorem path_degree (x : E → I) (z a : E) :
    0 < pathDegree x z a ∧ pathDegree x z a ≤ Fintype.card E := by
  have hd (e : E) : tally x (x e) ≤ Fintype.card E := Fintype.card_subtype_le _
  exact ⟨lt_max_of_lt_left (by exact_mod_cast tally_at x z),
    max_le (by exact_mod_cast hd z) (by exact_mod_cast hd a)⟩

theorem path_cube (x : E → I) (hp : p ∈ laws E) (hθ : 0 < θ)
    (h : ∀ e, p e * marginal x p (x e) * marginal y p (y e) = θ) (z a : E) :
    pathMass x p z a ^ 3 ≤ pathDegree x z a ^ 2 * θ := by
  have h' (e) (he : (tally x (x e):ℝ) ≤ pathDegree x z a) :
      marginal x p (x e) ^ 3 ≤ pathDegree x z a ^ 2 * θ :=
    (row_cube x hp h e).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) he 2) hθ.le)
  unfold pathMass
  rcases le_total (marginal x p (x z)) (marginal x p (x a)) with he|he
  · rw [max_eq_right he]
    exact h' a (le_max_right _ _)
  rw [max_eq_left he]
  exact h' z (le_max_left _ _)

end ATG.Graphs
