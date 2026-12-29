module

public import ATG.Cancellation.Probe
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Simultaneous scaling from witnesses that are nonzero one position at a time. -/

@[expose] public section
noncomputable section
namespace ATG.Cancellation

open Module Submodule

variable {𝕜 I D V : Type} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V]
  {P Q : I → V}

/-- The support of the local scale factors selects a common witness along each
nonzero coordinate relation. No generic linear functional is needed. -/
theorem common_scalars (a : D → I) (α β : I → D → 𝕜) (c : I → I → 𝕜)
    (hc : ∀ i, c i i ≠ 0)
    (he : ∀ i b k, α i b * c k (a b) = β i b * c k i) :
    ∃ d : I → 𝕜, (∀ i, d i ≠ 0) ∧ ∀ i b, α i b * d (a b) = β i b * d i := by
  let S (i : I) := {k : I | c k i ≠ 0}
  have hs (i : I) : (S i).Nonempty := ⟨i,hc i⟩
  let r (i : I) := (hs i).choose
  refine ⟨fun i => c (r i) i, fun i => (hs i).choose_spec, fun i b => ?_⟩
  by_cases hα : α i b = 0
  · rw [hα, zero_mul, ← he, hα, zero_mul]
  have hβ : β i b ≠ 0 := by
    intro hz
    exact mul_ne_zero hα (hc _) ((he i b (a b)).trans (by rw [hz, zero_mul]))
  have e : S (a b) = S i := by
    ext k
    change c k (a b) ≠ 0 ↔ c k i ≠ 0
    simpa [hα,hβ] using (show α i b * c k (a b) ≠ 0 ↔ β i b * c k i ≠ 0 by rw [he])
  have er : r (a b) = r i := by
    have pick {s t : Set I} (hs : s.Nonempty) (ht : t.Nonempty) (he : s = t) :
        hs.choose = ht.choose := by subst t; rfl
    exact pick _ _ e
  simp only [er, he]

variable [Fintype D]

theorem Reaches.independent (h : Reaches 𝕜 P Q) (a : D → I)
    (hi : LinearIndependent 𝕜 (Q ∘ a)) : LinearIndependent 𝕜 (P ∘ a) := by
  refine Fintype.linearIndependent_iff.mpr fun zs hs b => ?_
  obtain ⟨f,c,hc,hf⟩ := h (a b)
  have he := congrArg f hs
  simp only [map_sum, map_smul, Function.comp_apply, hf, smul_smul, map_zero] at he
  exact (mul_eq_zero.mp (Fintype.linearIndependent_iff.mp hi
    (fun j => zs j * c (a j)) he b)).resolve_right hc

theorem Reaches.coordinates (h : Reaches 𝕜 P Q) (a : D → I) (α : I → D → 𝕜)
    (hp : ∀ i, ∑ b, α i b • P (a b) = P i) (hi : LinearIndependent 𝕜 (Q ∘ a)) :
    ∃ d : I → 𝕜, (∀ i, d i ≠ 0) ∧ ∀ i, ∑ b, α i b • d (a b) • Q (a b) = d i • Q i := by
  choose f c hc hf using h
  have hsum (k i : I) : ∑ b, (α i b * c k (a b)) • Q (a b) = c k i • Q i := by
    simpa only [map_sum,map_smul,hf,smul_smul] using congrArg (f k) (hp i)
  let β (i : I) (b : D) := (c i i)⁻¹ * (α i b * c i (a b))
  have hβ (i : I) : ∑ b, β i b • Q (a b) = Q i := by
    simp only [β, mul_smul (c i i)⁻¹, ← Finset.smul_sum]
    rw [hsum, inv_smul_smul₀ (hc i)]
  have he (i : I) (b : D) (k : I) : α i b * c k (a b) = β i b * c k i := by
    have eq : ∑ j, (α i j * c k (a j) - c k i * β i j) • (Q ∘ a) j = 0 := by
      simp only [Function.comp_apply, sub_smul, Finset.sum_sub_distrib, hsum]
      simp only [mul_smul, ← Finset.smul_sum, hβ, sub_self]
    rw [mul_comm (β i b)]
    exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hi _ eq b)
  obtain ⟨d,hd,hd'⟩ := common_scalars a α β c hc he
  refine ⟨d,hd,fun i => ?_⟩
  simp only [← mul_smul,hd']
  simp_rw [mul_comm _ (d i), mul_smul, ← Finset.smul_sum, hβ]

variable [FiniteDimensional 𝕜 V]

omit [Fintype D] in
theorem Reaches.extend (h : Reaches 𝕜 P Q) (h' : Reaches 𝕜 Q P) :
    ∃ e : V ≃ₗ[𝕜] V, ∀ i, ∃ c : 𝕜, c ≠ 0 ∧ e (P i) = c • Q i := by
  obtain ⟨J,a,_,hs,hp⟩ := exists_linearIndependent' 𝕜 P
  have : Finite J := hp.finite
  let _ := Fintype.ofFinite J
  have hq := h'.independent a hp
  have ha (i : I) : ∃ α : J → 𝕜, ∑ b, α b • P (a b) = P i :=
    (mem_span_range_iff_exists_fun 𝕜 (v := P ∘ a)).mp
      (by rw [hs]; exact subset_span (Set.mem_range_self i))
  choose α ha using ha
  obtain ⟨d,hd,he⟩ := h.coordinates a α ha hq
  have hq' : LinearIndependent 𝕜 (fun b => d (a b) • Q (a b)) := by
    refine Fintype.linearIndependent_iff.mpr fun c hc b => ?_
    simp only [← mul_smul] at hc
    exact (mul_eq_zero.mp (Fintype.linearIndependent_iff.mp hq
      (fun j => c j * d (a j)) hc b)).resolve_right (hd _)
  obtain ⟨e,hE⟩ := Submodule.exists_linearEquiv_restrict_eq
    ((Basis.span hp).equiv (Basis.span hq') (Equiv.refl J))
  have hB (b : J) : e (P (a b)) = d (a b) • Q (a b) := by
    have he' := hE (Basis.span hp b)
    rw [Basis.equiv_apply, Basis.span_apply, Basis.span_apply] at he'
    exact he'.symm
  refine ⟨e,fun i => ⟨d i,hd i,?_⟩⟩
  rw [← ha i, map_sum]
  simp only [map_smul,hB,he]

end ATG.Cancellation
