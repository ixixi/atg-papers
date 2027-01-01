module

public import ATG.Graphs.Realized.Bounds
public import ATG.Graphs.GraphWitness
public import ATG.Graphs.Plane.Existence

@[expose] public section

/-! The same ordered unit triangle is used for every graph, law and sequence.
The placement price is in bits and the graph conclusions use natural units. -/

noncomputable section
namespace ATG.Graphs

open ATG.A ATG.Types Real
open scoped Classical

section Graph

variable {E I J : Type} [Fintype E] [Fintype I] [Fintype J] [Nonempty E]

theorem placed_fee (T : Network.PlacedTriangle) (x : E → I) (y : E → J) :
    log 2 * T.read (fun i j e => edges x y i e j) = fee (middle (placed T)) x y := by
  apply placed_nats
  intro h
  obtain ⟨e⟩ := ‹Nonempty E›
  have he := congrFun (congrFun (congrFun h (x e)) (y e)) e
  simp [edges] at he

/-- The maximizing law and the explicit gap are independent of the placement. -/
theorem placed_classification {x : E → I} {y : E → J}
    (hi : Function.Injective (pair x y)) :
    ∃ p ∈ laws E, IsMaxOn (score x y) (laws E) p ∧
      ∀ T : Network.PlacedTriangle,
        GraphEstimate x y p (log 2 * T.read (fun i j e => edges x y i e j)) := by
  obtain ⟨p,hp,hm,hg⟩ := graph_estimate hi
  refine ⟨p,hp,hm,?_⟩
  intro T
  rw [placed_fee]
  exact hg _ (placed_system T)

end Graph

/-- Choose the radix and graph before the system, the triangle and the edge law. -/
theorem placed_fixed_entropy_gap (k : ℕ) (hk : 1000 ≤ k) :
    ∃ n m : ℕ, ∃ _ : NeZero m, ∃ r : Word k ≃ Fin (2^k),
      0 < n ∧ m = (2*n+1)^(2^k)-1 ∧
      let s := shifts m (2*n+1) r
      Function.Injective (pair Prod.fst (endpoint s)) ∧
      (∀ e e', MapsEdge Prod.fst (endpoint s) e e') ∧
      IsMaxOn (score Prod.fst (endpoint s)) (laws _) (flat _) ∧
      score Prod.fst (endpoint s) (flat _) + log 2 / 2 =
        3/2 * log ((2*m:ℕ):ℝ) + ((k:ℝ)+1)/2 * log 2 ∧
      ∀ (T : Network.PlacedTriangle) (p : ZMod (2*m) × Word k → ℝ), p ∈ laws _ →
        score Prod.fst (endpoint s) p + log 2 / 2 < log 2 * T.read (circulant s) := by
  obtain ⟨n,m,h₀,r,hn,hm,hi,ht,hmax,he,hg⟩ := specified_circulant k hk
  refine ⟨n,m,h₀,r,hn,hm,?_⟩
  intro s
  refine ⟨hi,ht,hmax,he,?_⟩
  intro T p hp
  have hs : circulant s = fun i j e => edges Prod.fst (endpoint s) i e j := by
    funext i j e
    simp [circulant,edges,endpoint,stepSize]
  rw [hs,placed_fee]
  have hu : score Prod.fst (endpoint s) p ≤ score Prod.fst (endpoint s) (flat _) := hmax hp
  apply (add_le_add hu le_rfl).trans_lt
  exact lt_of_eq_of_lt he (hg _ (placed_system T))

theorem plane_results (P : Network.System) : Results (Network.onTriangle P) :=
  system_results (system_of_ordinary (Network.plane_ordinary P))

theorem placed_results (T : Network.PlacedTriangle) : Results (placed T) :=
  system_results (placed_system T)

/-- A single whole-plane system and an ordered triangle in it realize all four
families of conclusions simultaneously. -/
theorem simultaneous_results :
    ∃ P : Network.System, Results (Network.onTriangle P) ∧
      ∃ T : Network.PlacedTriangle, T.H.system = P ∧ Results (placed T) := by
  obtain ⟨T⟩ := placed_exists
  exact ⟨T.H.system,plane_results _,T,rfl,placed_results T⟩

end ATG.Graphs
