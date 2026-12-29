module

public import ATG.Cancellation.GhzFactors
public import ATG.Cancellation.GhzScaled
public import ATG.Cancellation.GhzRank

/-! A determinant test for degenerations of projective records. -/

@[expose] public section
noncomputable section
namespace ATG.Cancellation

open Module Filter
open scoped Topology

variable {I V : Type} [Fintype I] [AddCommGroup V] [Module ℂ V]

namespace Slices

theorem cross_limit {r : ℕ} (z : ℕ → I → V) (u y : I → V) (a : ℕ → ℂ) (b : ℕ → I → ℂ)
    (hz : ∀ l : Dual ℂ V,
      Tendsto (fun n => a n * (∏ i, l (z n i)) ^ r) atTop (𝓝 ((∏ i, l (y i)) ^ r)))
    (hu : ∀ i (l : Dual ℂ V),
      Tendsto (fun n => l (b n i • z n i)) atTop (𝓝 (l (u i))))
    (l d : Dual ℂ V) :
    (∏ i, l (u i)) ^ r * (∏ i, d (y i)) ^ r =
    (∏ i, l (y i)) ^ r * (∏ i, d (u i)) ^ r := by
  have hb (k : Dual ℂ V) :
      Tendsto (fun n => (∏ i, k (b n i • z n i)) ^ r) atTop (𝓝 ((∏ i, k (u i)) ^ r)) :=
    (tendsto_finsetProd _ (fun i _ => hu i k)).pow r
  apply tendsto_nhds_unique ((hb l).mul (hz d))
  refine ((hz l).mul (hb d)).congr' (Eventually.of_forall fun n => ?_)
  simp only [map_smul,smul_eq_mul,Finset.prod_mul_distrib,mul_pow]
  ring

variable [FiniteDimensional ℂ V]

theorem normalized_subseq (z : ℕ → I → V) (hz : ∀ᶠ n in atTop, ∀ i, z n i ≠ 0) :
    ∃ (φ : ℕ → ℕ) (b : ℕ → I → ℂ) (u : I → V), StrictMono φ ∧
      (∀ i, u i ≠ 0) ∧ ∀ i (l : Dual ℂ V),
      Tendsto (fun n => l (b n i • z (φ n) i)) atTop (𝓝 (l (u i))) := by
  let e := (Module.finBasis ℂ V).equivFun
  let : NormedAddCommGroup V := NormedAddCommGroup.induced V _ e e.injective
  let : NormedSpace ℂ V := NormedSpace.induced ℂ V _ e
  have : ProperSpace V := FiniteDimensional.proper ℂ V
  let b (n : ℕ) (i : I) := (‖z n i‖ : ℂ)⁻¹
  let Z (n : ℕ) (i : I) := b n i • z n i
  have hZ : ∀ᶠ n in atTop, ∀ i, Z n i ∈ Metric.sphere (0 : V) 1 := by
    filter_upwards [hz] with n hn i
    simp [Z,b,norm_smul,hn i]
  have hc : IsCompact {w : I → V | ∀ i, w i ∈ Metric.sphere (0 : V) 1} :=
    isCompact_pi_infinite (fun i => isCompact_sphere _ _)
  obtain ⟨u,hu,φ,hφ,ht⟩ := hc.tendsto_subseq' (x := Z) hZ.frequently
  refine ⟨φ,b ∘ φ,u,hφ,fun i he => ?_,fun i l => ?_⟩
  · simpa [he,Metric.mem_sphere] using hu i
  · exact (l.continuous_of_finiteDimensional.tendsto _).comp (tendsto_pi_nhds.mp ht i)

theorem scaled_of_products {r : ℕ} (hr : 0 < r) {X Y : I → V} (hy : ∀ i, Y i ≠ 0)
    (f : ℕ → End ℂ V) (a : ℕ → ℂ)
    (h : ∀ l : Dual ℂ V,
      Tendsto (fun n => a n * (∏ i, l (f n (X i))) ^ r) atTop (𝓝 ((∏ i, l (Y i)) ^ r))) :
    ∃ (σ : Equiv.Perm I) (g : ℕ → End ℂ V) (c : ℕ → I → ℂ),
      ∀ i (l : Dual ℂ V), Tendsto (fun n => l (c n i • g n (X i))) atTop (𝓝 (l (Y (σ i)))) := by
  obtain ⟨d,hd⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℂ) Y hy
  have hz : ∀ᶠ n in atTop, ∀ i, f n (X i) ≠ 0 := by
    filter_upwards [(h d).eventually_ne (pow_ne_zero r
      (Finset.prod_ne_zero_iff.mpr (fun i _ => hd i)))] with n hn i hi
    have hh : ∏ j, d (f n (X j)) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
    exact hn (by simp [hh,hr.ne'])
  obtain ⟨φ,b,u,hφ,hu,hb⟩ := normalized_subseq (fun n i => f n (X i)) hz
  have he := cross_limit (r := r) (fun n i => f (φ n) (X i)) u Y (a ∘ φ) b
    (fun l => (h l).comp hφ.tendsto_atTop) hb
  obtain ⟨σ,c,_,hc⟩ := perm_of_cross hr u Y hu hy he
  refine ⟨σ,f ∘ φ,fun n i => c i * b n i,fun i l => ?_⟩
  simp only [Function.comp_apply,mul_smul,← hc i,map_smul]
  simpa only [map_smul] using (hb i l).const_smul (c i)

end Slices

variable [FiniteDimensional ℂ V]

/-- The same relabelling works for every column. Repetitions in either list are allowed. -/
theorem labelled_degenerates_iff {X Y : I → V} (hy : ∀ i, Y i ≠ 0) :
    Degenerates (labelled X) (labelled Y) ↔
      ∃ (σ : Equiv.Perm I) (f : ℕ → End ℂ V) (c : ℕ → I → ℂ),
        ∀ i (l : Dual ℂ V), Tendsto (fun n => l (c n i • f n (X i))) atTop
          (𝓝 (l (Y (σ i)))) := by
  classical
  constructor
  · intro h
    obtain ⟨f,a,hf⟩ := Slices.det_limit h
    exact Slices.scaled_of_products (r := 1) Nat.one_pos hy f a (by simpa using hf)
  · rintro ⟨σ,f,c,h⟩
    exact degenerates_of_scaled σ f c h

theorem rank_of_degenerates {X Y : I → V} (hy : ∀ i, Y i ≠ 0)
    (h : Degenerates (labelled X) (labelled Y)) :
    ∃ σ : Equiv.Perm I, ∀ s : Set I,
      finrank ℂ (Submodule.span ℂ (Set.range (fun i : s => Y (σ i)))) ≤
        finrank ℂ (Submodule.span ℂ (Set.range (fun i : s => X i))) := by
  obtain ⟨σ,f,c,hc⟩ := (labelled_degenerates_iff hy).mp h
  exact ⟨σ,rank_le_of_scaled σ f c hc⟩

theorem dependent_of_degenerates {X Y : I → V} (hy : Simple Y)
    (h : Degenerates (labelled X) (labelled Y)) :
    ∃ σ : Equiv.Perm I, ∀ s : Set I,
      ¬ LinearIndependent ℂ (fun i : s => X i) → ¬ LinearIndependent ℂ (fun i : s => Y (σ i)) := by
  classical
  obtain ⟨σ,hσ⟩ := rank_of_degenerates hy.1 h
  refine ⟨σ,fun s hx hi => hx ?_⟩
  apply linearIndependent_iff_card_le_finrank_span.mpr
  rw [← finrank_span_eq_card hi]
  exact hσ s

end ATG.Cancellation
