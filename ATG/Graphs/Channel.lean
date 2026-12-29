module

public import ATG.Graphs.Blend

/-! Disclosure from one side. A fixed conditional law is imposed by
cross multiplication, with no restrictions on unoccupied rows. -/

@[expose] public section
noncomputable section
namespace ATG.Graphs

open ATG.A ATG.Types Filter Topology Real Finset Equiv
open scoped Classical

variable {A I J W : Type} [Fintype A] [Fintype I] [Fintype J] [Fintype W]
  {f : Evaluation} {p q : A → ℝ} {l : A → I} {r : A → J} {c : I → J → ℝ}

omit [Fintype I] in
theorem marginal_blend (l : A → I) (a b : ℝ) (p q : A → ℝ) :
    marginal l (a • p + b • q) = a • marginal l p + b • marginal l q := by
  funext i
  simp only [marginal,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro d _
  split <;> simp

def channelLaws (l : A → I) (r : A → J) (c : I → J → ℝ) : Set (A → ℝ) :=
  {p | p ∈ laws A ∧ ∀ i j, marginal (pair l r) p (i,j) = marginal l p i * c i j}

omit [Fintype I] [Fintype J] in
theorem convex_channel (l : A → I) (r : A → J) (c : I → J → ℝ) :
    Convex ℝ (channelLaws l r c) := by
  intro p hp q hq a b ha hb hab
  refine ⟨convex_laws A hp.1 hq.1 ha hb hab,fun i j => ?_⟩
  rw [marginal_blend,marginal_blend]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,hp.2,hq.2]
  ring

theorem entropy_observe (l : A → I) (p : A → ℝ) :
    entropy (marginal l p) = -(∑ d, p d * log (marginal l p (l d))) := by
  rw [entropy_eq,sum_marginal_mul l p (fun i => log (marginal l p i))]

theorem entropy_channel (hp : p ∈ channelLaws l r c) :
    entropy (marginal (pair l r) p) =
      entropy (marginal l p) - ∑ d, p d * log (c (l d) (r d)) := by
  rw [entropy_observe,entropy_observe,← neg_add',← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro d _
  rcases (hp.1.1 d).eq_or_lt with hd|hd
  · simp [← hd]
  have hx : 0 < marginal l p (l d) := hd.trans_le (le_marginal l hp.1 d)
  have hy : 0 < marginal (pair l r) p (l d,r d) :=
    hd.trans_le (le_marginal (pair l r) hp.1 d)
  rw [hp.2] at hy
  have hz := (pos_of_mul_pos_right hy hx.le).ne'
  rw [show pair l r d = (l d,r d) from rfl,hp.2,log_mul hx.ne' hz,mul_add]

theorem gain_channel (f : Evaluation) (hp : p ∈ channelLaws l r c) :
    gain f l r p = corrected f l r p + (∑ d, p d * log (c (l d) (r d))) / 2 := by
  rw [gain_formula,entropy_channel hp,corrected]
  ring

theorem channel_concave (hf : LocalRules f) (hm : Multiplicative f)
    (l : A → I) (r : A → J) (c : I → J → ℝ) :
    ConcaveOn ℝ (channelLaws l r c) (gain f l r) := by
  refine ⟨convex_channel l r c,?_⟩
  intro p hp q hq a b ha hb hab
  have ht := convex_channel l r c hp hq ha hb hab
  have hh := (corrected_concave hf hm l r).2 hp.1 hq.1 ha hb hab
  rw [gain_channel f hp,gain_channel f hq,gain_channel f ht]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,mul_assoc,sum_add_distrib,← mul_sum] at *
  linarith only [hh]

theorem disclosure (hf : LocalRules f) (hm : Multiplicative f)
    {w : W → ℝ} {u : W → A → ℝ} (hw : w ∈ laws W)
    (hu : ∀ i, u i ∈ channelLaws l r c) :
    (∑ i, w i * gain f l r (u i)) ≤ gain f l r (∑ i, w i • u i) :=
  (channel_concave hf hm l r c).le_map_sum (fun i _ => hw.1 i) hw.2 (fun i _ => hu i)

end ATG.Graphs
