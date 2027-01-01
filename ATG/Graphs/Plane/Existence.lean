module

public import ATG.A.Planar.Existence
public import ATG.Graphs.Plane.Rules

@[expose] public section

/-! A single placement supplies all graph prices, in bits and in natural
units. The placement may be chosen before the graph and its edge law. -/

noncomputable section
namespace ATG.Graphs

open ATG.A ATG.A.Network

/-- Read the three legs in order on the given triangle. -/
def placed (T : PlacedTriangle) : Evaluation :=
  onTriangle T.reposition.system

theorem placed_system (T : PlacedTriangle) : ATG.Graphs.System (placed T) :=
  system_of_ordinary (plane_ordinary T.reposition.system)

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

theorem placed_bits (T : PlacedTriangle) (X : Triple I J K) (hx : X ≠ 0) :
    T.read X = bits (placed T X) := by
  have hf := (placed_system T).1.1
  rw [← T.price_eq]
  exact triangle_bits T.reposition.system X
    (zero_lt_one.trans_le (one_le_price hf.1 hf.2.2 hx))

theorem placed_nats (T : PlacedTriangle) (X : Triple I J K) (hx : X ≠ 0) :
    Real.log 2 * T.read X = 3/2 * Real.log (placed T X) := by
  have h := Real.log_pos (by norm_num : (1:ℝ) < 2)
  rw [placed_bits T X hx,bits,Real.logb]
  field_simp

section

variable (P : ATG.A.Network.System) (x y z : Plane)
    (hxy : dist x y = 1) (hyz : dist y z = 1) (hxz : dist x z = 1)

/-- Put the given price system on any ordered unit equilateral triangle. -/
def placement : PlacedTriangle :=
  ⟨compatible P,x,y,z,hxy,hyz,hxz⟩

theorem placement_price (X : Triple I J K) :
    (placement P x y z hxy hyz hxz).read X = P.price (triRaw X) ![x,y,z] :=
  rfl

theorem placement_bits (X : Triple I J K) (hx : X ≠ 0) :
    P.price (triRaw X) ![x,y,z] = bits (placed (placement P x y z hxy hyz hxz) X) :=
  placed_bits (placement P x y z hxy hyz hxz) X hx

end

theorem placed_exists : Nonempty PlacedTriangle := by
  obtain ⟨P⟩ := plane_exists
  exact ⟨standard (compatible P)⟩

theorem system_exists : ∃ f : Evaluation, ATG.Graphs.System f := by
  obtain ⟨T⟩ := placed_exists
  exact ⟨placed T, placed_system T⟩

end ATG.Graphs
