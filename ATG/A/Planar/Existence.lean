module

public import ATG.A.Planar.Individual
public import OAI.LinearAlgebra.SpectralBooks.EveryField

@[expose] public section

/-! The whole plane exists, and the same pencil works for every nonempty
subfamily, in particular for the family of all placements. -/

noncomputable section
namespace ATG.A.Network
open OAI.LinearAlgebra.SpectralBooks

theorem plane_exists : Nonempty System :=
  ⟨(matrix_spectral_plane ℂ).choose⟩

theorem spectral_exists : ∃ H : NetworkValue, Spectral H := by
  obtain ⟨P⟩ := plane_exists
  exact ⟨planeValue P, plane_spectral P⟩

theorem ordinary_exists : ∃ f : Evaluation, Ordinary f := by
  obtain ⟨P⟩ := plane_exists
  exact ⟨onTriangle P, plane_ordinary P⟩

theorem compatible_exists : Nonempty Compatible := by
  obtain ⟨P⟩ := plane_exists
  exact ⟨compatible P⟩

theorem uniform_separation (a : ℕ) (ha : 39 ≤ a) :
    Nonempty Compatible ∧ Nonempty PlacedTriangle ∧
    ∃ A V : Matrix (Fin (2 ^ (64*a))) (Fin (2 ^ (65*a))) ℚ,
      Uniform A ∧ ClosePencil A V ∧ Universal a A V ∧
      BoundsAt a A V (fun _ => True) ∧
      (∀ D : Compatible → Prop, (∃ H, D H) → BoundsAt a A V D) ∧
      ∀ t : ℂ, t ≠ 0 →
        TwoPrices a (extend ℂ A) (extend ℂ A + t • extend ℂ V) ∧
        let g := sInf (trianglePrices (fun _ => True) (extend ℂ A + t • extend ℂ V)) -
          sSup (prices LocalRules (extend ℂ A))
        g ∈ Set.Icc (jump (gain a)) ((a:ℝ) / 2) ∧ 0.15 * a - 5.8 < g ∧ (a = 64 → 5 < g) := by
  obtain ⟨A,V,hA,hV,hu,h⟩ := uniform_triangles a ha
  obtain ⟨H⟩ := compatible_exists
  refine ⟨⟨H⟩,⟨standard H⟩,A,V,hA,hV,hu,h (fun _ => True) ⟨H,trivial⟩,h,?_⟩
  intro t ht
  exact ⟨hu.individual hA ht,(hu (fun _ => True) ⟨standard H,trivial⟩ t ht).2⟩

theorem rational_realizations (a : ℕ) (ha : 39 ≤ a) :
    Nonempty PlacedTriangle ∧
    ∃ A : Matrix (Fin (2 ^ (64*a))) (Fin (2 ^ (65*a))) ℚ,
      ∀ N : Seminorm ℝ (Matrix (Fin (2 ^ (64*a))) (Fin (2 ^ (65*a))) ℝ),
        ∀ ε : ℝ, 0 < ε →
          ∃ B, N (extend ℝ B - extend ℝ A) < ε ∧ RationalPair a A B := by
  obtain ⟨_,hne,A,V,hA,hV,hu,_⟩ := uniform_separation a ha
  exact ⟨hne,A,fun N _ he => hu.neighbors hA hV N he⟩

end ATG.A.Network
