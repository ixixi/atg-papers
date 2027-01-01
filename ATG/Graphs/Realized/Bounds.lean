module

public import ATG.Graphs.OptimalLaw
public import ATG.Graphs.Endpoints
public import ATG.Graphs.SupportLaw
public import ATG.Graphs.ListInputs
public import ATG.Graphs.Near

@[expose] public section

/-! The conclusions for one evaluation, with the finite sets and the sequences
of graphs quantified inside the statement. -/

noncomputable section
namespace ATG.Graphs

open ATG.A ATG.B ATG.Types Filter Topology Real
open scoped Classical

attribute [local instance] componentFinite

section Graph

variable {E I J : Type} [Fintype E] [Fintype I] [Fintype J]

/-- Classification in natural units, including the maximizing law in the equality case. -/
def GraphEstimate (x : E → I) (y : E → J) (p : E → ℝ) (v : ℝ) : Prop :=
  score x y p ≤ v ∧ (v = score x y p ↔ Bicliques x y) ∧
  (Bicliques x y → p = (fun e => blockMass x y e / componentTotal x y) ∧
    v = 3/2 * log (componentTotal x y)) ∧
  (¬ Bicliques x y → ∀ q ∈ laws E,
    1/(12500*(Fintype.card E:ℝ)^((7:ℝ)/3)) < v - score x y q)

/-- A single law maximizes the score for every admissible price. -/
theorem graph_estimate [Nonempty E] {x : E → I} {y : E → J}
    (hi : Function.Injective (pair x y)) :
    ∃ p ∈ laws E, IsMaxOn (score x y) (laws E) p ∧
      ∀ f : Evaluation, System f → GraphEstimate x y p (fee (middle f) x y) := by
  by_cases h : Bicliques x y
  · obtain ⟨hp,hm,hv,he⟩ := optimal_law hi h
    refine ⟨_,hp,hm,?_⟩
    intro f hf
    have eq := (he _ hf.2).trans hv.symm
    exact ⟨eq.ge,iff_of_true eq h,fun _ => ⟨rfl,he _ hf.2⟩,fun hn => (hn h).elim⟩
  obtain ⟨p,hp,hm,hg,_⟩ := graph_classification hi
  have hn := mt no_path_iff.mpr h
  push Not at hn
  obtain ⟨z,a,b,ht⟩ := hn
  refine ⟨p,hp,hm,?_⟩
  intro f hf
  have he := (graph_number hf hp hi ht hm).2
  exact ⟨(hg f hf).1,(hg f hf).2,fun hb => (h hb).elim,
    fun _ _ hq => he.trans_le (sub_le_sub_left (hm hq) _)⟩

end Graph

/-- Equality and the residual information bound after deleting null outcomes. -/
def LawEstimate (g : Evaluation) : Prop :=
  ∀ {A I J : Type} [Fintype A] [Fintype I] [Fintype J]
    (x : A → I) (y : A → J) (p : A → ℝ), p ∈ laws A →
    let u : {a // 0 < p a} → A := Subtype.val
    let c := component (x ∘ u) (y ∘ u)
    0 ≤ gain g x y p ∧
    (gain g x y p = 0 ↔ ComponentProduct (x ∘ u) (y ∘ u) (positiveLaw p)) ∧
    (gain g x y p = 0 ↔ information x y p = entropy (marginal c (positiveLaw p))) ∧
    gain g x y p ≤ alpha g * (information x y p - entropy (marginal c (positiveLaw p)))

/-- Sharpness, the cycle comparison for every nonzero two-row list, and finite bounds. -/
def CoefficientEstimate (f : Evaluation) : Prop :=
  let g : Evaluation := middle f
  1/4300 < alpha g ∧ alpha g ≤ 1/2 ∧
  Tendsto (fun u => (1-2*u) * threeGain g u u / u^2) (𝓝[>] 0) (𝓝 (alpha g)) ∧
  IsLUB (informationRatios g) (alpha g) ∧
  (∀ b : ℝ, (∀ q ∈ laws (Fin 3), (∀ a, 0 < q a) →
    gain g leftBit rightBit q ≤ b *
      (information leftBit rightBit q - entropy (marginal (component leftBit rightBit) q))) →
    alpha g ≤ b) ∧
  1/37500 < threeGain g (1/3) (1/3) ∧
  log 2 * 0.00256 < cycleGain g 4096 ∧ 0.00176 < cycleGain g 4096 ∧
  ∃ t : ℝ, Tendsto (cycleGain g) atTop (𝓝 t) ∧
    (∀ m : ℕ, 2 ≤ m → |cycleGain g m - t| ≤ opening m) ∧
    ∀ {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] (X : Matrix (ZMod 2) I ℂ),
      X ≠ 0 → log 2 * (bits (f (listTensor X)) - logb 2 (Fintype.card I) - 1/2) ≤ t

/-- The converse retains both hypotheses on the loss coefficient and density. -/
def LossEstimate (g : Evaluation) : Prop :=
  ∀ {E I J : ℕ → Type} [∀ k, Fintype (E k)] [∀ k, Fintype (I k)] [∀ k, Fintype (J k)]
    [∀ k, Nonempty (E k)] [∀ k, Nonempty (I k)] [∀ k, Nonempty (J k)]
    (x : ∀ k, E k → I k) (y : ∀ k, E k → J k),
    (∀ k, Function.Injective (pair (x k) (y k))) → (∀ k, 0 < holes (E k) (I k) (J k)) →
    let small := Tendsto (fun k => scatter (x k) (y k)) atTop (𝓝 0)
    let asymptotic := Tendsto (fun k => loss g (x k) (y k) / holes (E k) (I k) (J k))
      atTop (𝓝 (coefficient g))
    (small → asymptotic) ∧
    (0 < coefficient g → Tendsto (fun k => holes (E k) (I k) (J k)) atTop (𝓝 0) →
      (asymptotic ↔ small))

def Results (f : Evaluation) : Prop :=
  (∀ {E I J : Type} [Fintype E] [Fintype I] [Fintype J] [Nonempty E]
    (x : E → I) (y : E → J), Function.Injective (pair x y) →
    ∃ p ∈ laws E, IsMaxOn (score x y) (laws E) p ∧ GraphEstimate x y p (fee (middle f) x y)) ∧
  LawEstimate (middle f) ∧ CoefficientEstimate f ∧ LossEstimate (middle f)

theorem system_results {f : Evaluation} (hf : System f) : Results f := by
  refine ⟨?_,?_,?_,?_⟩
  · intro E I J _ _ _ _ x y hi
    obtain ⟨p,hp,hm,hg⟩ := graph_estimate hi
    exact ⟨p,hp,hm,hg f hf⟩
  · intro A I J _ _ _ x y p hp
    exact ⟨gain_nonneg hf.2 x y hp,support_equality hf hp x y⟩
  · obtain ⟨t,ht,he⟩ := cycle_limit hf.2
    obtain ⟨hc,hd⟩ := cycle_number hf
    refine ⟨alpha_number hf,(alpha_bounds hf.2).2,balanced_limit hf.2,sharp_constant hf.2,
      fun _ => residual_sharp hf.2,path_number hf,hc,hd,t,ht,he,?_⟩
    intro I _ _ _ X hX
    exact binary_nonzero hf ht X hX
  · intro E I J _ _ _ _ _ _ x y hi h
    exact ⟨first_order hf.2 hi h,fun hc => first_order_iff hf.2 hc hi h⟩

end ATG.Graphs
