module

public import ATG.Cancellation.Bare
public import ATG.Cancellation.GhzDet
public import ATG.Cancellation.GhzDot
public import ATG.Cancellation.MultiCancel

/-! Joint conclusions in the introduction and the determinant criterion. -/

@[expose] public section
noncomputable section
namespace ATG.Cancellation

open Module Filter
open scoped Topology

variable {I : Type} [Fintype I]

theorem reversible_chain {𝕜 V A B C : Type} [Field 𝕜]
    [AddCommGroup V] [Module 𝕜 V] [FiniteDimensional 𝕜 V]
    [AddCommGroup A] [Module 𝕜 A] [FiniteDimensional 𝕜 A]
    [AddCommGroup B] [Module 𝕜 B]
    [AddCommGroup C] [Module 𝕜 C] [FiniteDimensional 𝕜 C]
    {X Y : I → V} {R : A →ₗ[𝕜] B →ₗ[𝕜] C}
    (hx : ∀ i, X i ≠ 0) (hy : ∀ i, Y i ≠ 0) (hr : R ≠ 0) :
    (LocalEquiv (mixed X R) (mixed Y R) ↔ ProjectiveEquivOver 𝕜 X Y) ∧
    (ProjectiveEquivOver 𝕜 X Y ↔ LocalEquiv (labelledOver 𝕜 X) (labelledOver 𝕜 Y)) :=
  ⟨mixed_iff_projective_over hx hy hr,(labelled_iff_projective hx hy).symm⟩

theorem reversible_preserves_bare {𝕜 V A B C : Type} [Field 𝕜]
    [AddCommGroup V] [Module 𝕜 V] [FiniteDimensional 𝕜 V]
    [AddCommGroup A] [Module 𝕜 A] [FiniteDimensional 𝕜 A]
    [AddCommGroup B] [Module 𝕜 B]
    [AddCommGroup C] [Module 𝕜 C] [FiniteDimensional 𝕜 C]
    {X Y : I → V} {R : A →ₗ[𝕜] B →ₗ[𝕜] C}
    (hx : ∀ i, X i ≠ 0) (hy : ∀ i, Y i ≠ 0) (hr : R ≠ 0) :
    LocalEquiv (mixed X R) (mixed Y R) ↔
      LocalEquiv (labelledOver 𝕜 X) (labelledOver 𝕜 Y) :=
  let h := reversible_chain hx hy hr
  h.1.trans h.2

theorem arbitrary_output (d : ℕ) (hd : 0 < d) :
    ∃ (X : Unit → Fin d → ℂ) (R : ℂ →ₗ[ℂ] ℂ →ₗ[ℂ] ℂ), (∀ i, X i ≠ 0) ∧ R ≠ 0 ∧
      mixed X R ≠ 0 ∧ finrank ℂ (TensorProduct ℂ (Fin d → ℂ) ℂ) = d := by
  let X := fun _ : Unit => (1 : Fin d → ℂ)
  let _ : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  refine ⟨X,LinearMap.mul ℂ ℂ,fun _ => one_ne_zero,scalar_ne_zero ℂ,?_,?_⟩
  · intro h
    have hh := mixed_scalar (𝕜 := ℂ) X 1 1
    rw [h] at hh
    have he := congrFun hh (⟨0,hd⟩ : Fin d)
    simp [X,labelledOver] at he
  · rw [(TensorProduct.rid ℂ (Fin d → ℂ)).finrank_eq, finrank_pi, Fintype.card_fin]

theorem ghz_eq_labelled (q : ℕ) :
    ghz q = labelled (fun i : Fin q => Pi.single i (1 : ℂ)) := by
  apply LinearMap.ext
  intro a
  apply LinearMap.ext
  intro b
  funext i
  change a i * b i = (∑ j, (a j * b j) • (Pi.single j (1 : ℂ) : Fin q → ℂ)) i
  simp [Finset.sum_apply,Pi.single_apply]

/-- A single test separates distinct entries, also within either list.
In the determinant argument the mixed pairs alone suffice for matching. -/
theorem separate_finite_lists {V : Type} [AddCommGroup V] [Module ℂ V]
    (u v : I → V) : ∃ k : Dual ℂ V, ∀ i j : I ⊕ I,
      k (Sum.elim u v i) = k (Sum.elim u v j) → Sum.elim u v i = Sum.elim u v j := by
  let z := Sum.elim u v
  let J := {p : (I ⊕ I) × (I ⊕ I) // z p.1 ≠ z p.2}
  obtain ⟨k,hk⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℂ)
    (fun p : J => z p.val.1 - z p.val.2) (fun p => sub_ne_zero.mpr p.property)
  refine ⟨k,fun i j h => ?_⟩
  by_contra he
  apply hk ⟨(i,j),he⟩
  rw [map_sub,sub_eq_zero]
  exact h

theorem labelled_scaled_rank_iff {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {X Y : I → V} (hy : ∀ i, Y i ≠ 0) :
    Degenerates (labelled X) (labelled Y) ↔
      ∃ (σ : Equiv.Perm I) (f : ℕ → End ℂ V) (c : ℕ → I → ℂ),
        (∀ i (l : Dual ℂ V), Tendsto (fun n => l (c n i • f n (X i))) atTop
          (𝓝 (l (Y (σ i))))) ∧
        ∀ s : Set I,
          finrank ℂ (Submodule.span ℂ (Set.range (fun i : s => Y (σ i)))) ≤
          finrank ℂ (Submodule.span ℂ (Set.range (fun i : s => X i))) := by
  constructor
  · intro h
    obtain ⟨σ,f,c,hc⟩ := (labelled_degenerates_iff hy).mp h
    exact ⟨σ,f,c,hc,rank_le_of_scaled σ f c hc⟩
  · rintro ⟨σ,f,c,h,_⟩
    exact degenerates_of_scaled σ f c h

end ATG.Cancellation
