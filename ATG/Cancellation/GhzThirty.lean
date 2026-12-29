module

public import ATG.Cancellation.GhzDivisor

/-! The three source blocks and the parity criterion on thirty labels. -/

@[expose] public section
noncomputable section
namespace ATG.Cancellation.GHZ

open Module Submodule

def tableRow (i : BlockIdx 2) : (ℕ × ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ) :=
  ((parts 2 i 0, parts 2 i 1, parts 2 i 2),
    (splitLengths i 1 true, splitLengths i 1 false),
    (splitLengths i 0 true, splitLengths i 0 false),
    (lengths 2 (i,true), lengths 2 (i,false)))

theorem table_thirty :
    tableRow 0 = ((3,4,1), (4,4), (3,5), (3,5)) ∧
    tableRow 1 = ((3,5,2), (5,5), (3,7), (4,6)) ∧
    tableRow 2 = ((5,6,1), (6,6), (5,7), (5,7)) := by
  simp only [tableRow, splitLengths, parts_sum]
  decide

/-- One pair of configurations works in exactly the even positive dimensions. -/
theorem thirty :
    ∃ X Y : Fin 30 → Fin 24 → ℂ, Simple X ∧ Simple Y ∧
      span ℂ (Set.range X) = ⊤ ∧ span ℂ (Set.range Y) = ⊤ ∧
      finrank ℂ (lineAlgebra X) = 3 ∧ finrank ℂ (lineAlgebra Y) = 6 ∧
      ¬Degenerates (labelled X) (labelled Y) ∧
      (∀ q, Degenerates (mixed X (ghz q)) (mixed Y (ghz q)) ↔ Even q) ∧
      Degenerates (mixed X (ghz 2)) (mixed Y (ghz 2)) ∧
      ¬Degenerates (mixed X (ghz 3)) (mixed Y (ghz 3)) ∧
      Degenerates (mixed X (ghz 4)) (mixed Y (ghz 4)) := by
  obtain ⟨X,Y,hx,hy,hx',hy',hc,hc',hbare,h,_⟩ := standard_divisor (m := 2) le_rfl
  refine ⟨X,Y,hx,hy,hx',hy',hc,hc',hbare,fun q => ?_, nonmonotone le_rfl h⟩
  exact (h q).trans even_iff_two_dvd.symm

end ATG.Cancellation.GHZ
