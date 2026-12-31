module

public import ATG.A.CVZ.ListEntropy
public import ATG.A.CVZ.Identification

/-! The singleton quantum functional exists for every split of the two
label weights, including the boundary splits.

The quantum functional of Christandl, Vrana and Zuiddam is expressed via
normalized local images in marginal eigenbases. We give a direct proof of
the required properties. A weighted QR factorization gives an upper bound
by a logarithmic support cover. Conversely, minimizing the squared norm
in a diagonal factorization makes all three marginal matrices diagonal by
the equality case of weighted AM–GM. Increasing the exponents in this
factorization produces a tight cover by compactness. This proves the
direction of the support formula of Sakabe, Doğan and Walter needed to
combine the covers on sums and products. For labelled lists, the required
entropy bound in the original basis follows from a one-sided variation.
-/

@[expose] public section
noncomputable section
namespace ATG.A.CVZ
open Real

/-- The singleton quantum functional, optimized over local linear images
and expressed in eigenbases of their three normalized marginals. -/
theorem singleton_data {x y b : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hb : 0 < b) (hb' : b < 1) (hxy : x+y = 1-b) :
    SingletonData x y b (quantum x y b) := by
  refine ⟨quantum_monotone hx hy hb.le,quantum_additive hx hy hb.le (by linarith),
    quantum_multiplicative hx hy hb.le,?_,?_,?_⟩
  · intro I J K _ _ _
    exact quantum_zero _ _ _
  · intro I J K _ _ _ _ _ _ _ _ _ X hm
    exact quantum_mixed hx hy hb.le hm
  · intro E _ _ W hn
    obtain ⟨P,hP,hmax⟩ := best_law (x+y) b hn
    have hc := optimal_cover (by linarith : 0 < x+y) hb hP hmax
    have hu := log_le_log (quantum_pos hx hy hb.le hn) (hc.quantum_le hx hy hb.le)
    rw [log_exp,listScore,add_mul] at hu
    exact ⟨P,hP.pos,hP.total,fun i j h he => h.ne' (hP.vanish i j he),hu⟩

theorem singleton_existence : SingletonExistence := by
  intro x y b hx hy hb hb' hxy
  exact ⟨quantum x y b, singleton_data hx hy hb hb' hxy⟩

end ATG.A.CVZ
