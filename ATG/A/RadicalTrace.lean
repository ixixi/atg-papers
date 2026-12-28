module

public import ATG.A.RadicalNorm
public import Mathlib.RingTheory.Trace.Basic

/-! Rational relations between positive real radicals split according
to rational ratios. We prove the required case by taking field traces. -/

@[expose] public section
noncomputable section
namespace ATG.A
open Finset IntermediateField Module Polynomial

theorem rational_radical_power {L : IntermediateField ℚ ℝ} [FiniteDimensional ℚ L]
    {x : L} (hx : 0 < (x:ℝ)) {q : ℕ} (hq : 0 < q) {n : ℚ} (hn : (x:ℝ)^q = n) :
    ∃ a : ℚ, x ^ finrank ℚ ℚ⟮x⟯ = algebraMap ℚ L a := by
  let u := AdjoinSimple.gen ℚ x
  let d := finrank ℚ ℚ⟮x⟯
  have hu : u ^ q = algebraMap ℚ ℚ⟮x⟯ n := by
    apply (algebraMap ℚ⟮x⟯ L).injective
    rw [map_pow,← IsScalarTower.algebraMap_apply,show (algebraMap ℚ⟮x⟯ L) u = x from rfl]
    apply L.val.injective
    simpa using hn
  have h : (Algebra.norm ℚ u) ^ q = n ^ d := by
    rw [← map_pow,hu,Algebra.norm_algebraMap]
  refine ⟨|Algebra.norm ℚ u|,?_⟩
  have hh : (x:ℝ)^d = (|Algebra.norm ℚ u|:ℚ) := by
    apply (pow_left_inj₀ (by positivity) (by positivity) hq.ne').mp
    rw [← pow_mul,mul_comm d q,pow_mul,hn,← Rat.cast_pow _ q,← abs_pow,h,Rat.cast_abs,
      Rat.cast_pow,← hn,abs_of_pos (by positivity)]
  apply L.val.injective
  simpa [d] using hh

theorem irrational_radical_trace {L : IntermediateField ℚ ℝ} [FiniteDimensional ℚ L]
    {x : L} (hx : 0 < (x:ℝ)) {q : ℕ} (hq : 0 < q) {n : ℚ} (hn : (x:ℝ)^q = n)
    (hi : ¬∃ a : ℚ, (x:ℝ) = a) : Algebra.trace ℚ L x = 0 := by
  let d := finrank ℚ ℚ⟮x⟯
  have hd : 0 < d := Module.finrank_pos
  have hd' : d ≠ 1 := by
    intro h
    obtain ⟨a,ha⟩ := IntermediateField.mem_bot.mp (finrank_adjoin_simple_eq_one_iff.mp h)
    exact hi ⟨a,by simpa using congrArg L.val ha.symm⟩
  obtain ⟨a,ha⟩ := rational_radical_power hx hq hn
  have he : (X:ℚ[X])^d - C a = minpoly ℚ x := by
    apply minpoly.unique ℚ x (monic_X_pow_sub_C _ hd.ne')
    · rw [map_sub,map_pow,aeval_X,aeval_C,sub_eq_zero]
      exact ha
    intro p hp h
    rw [degree_X_pow_sub_C hd]
    have h₁ := minpoly.min ℚ x hp h
    rw [degree_eq_natDegree (minpoly.ne_zero (IsIntegral.of_finite ℚ x)),
      ← IntermediateField.adjoin.finrank (IsIntegral.of_finite ℚ x)] at h₁
    exact h₁
  rw [trace_eq_finrank_mul_minpoly_nextCoeff,← he,
    nextCoeff_of_natDegree_pos (by rw [natDegree_X_pow_sub_C]; exact hd),
    natDegree_X_pow_sub_C,coeff_sub,coeff_X_pow,coeff_C,
    ite_eq_right (by omega),ite_eq_right (by omega),sub_zero,neg_zero,mul_zero]

theorem radical_cancel {q : ℕ} (hq : 0 < q) (S : Finset ℝ) (x : ℝ → ℝ)
    (c : ℝ → ℤ) (hs : ∀ t ∈ S, 0 < x t ∧ ∃ n : ℚ, x t ^ q = n)
    (he : ∑ t ∈ S, (c t:ℝ) * x t = 0) (a : ℝ) (ha : a ∈ S) :
    ∃ T : Finset ℝ, a ∈ T ∧ T ⊆ S ∧
      (∀ t ∈ S, (∃ v : ℚ, x t / x a = (v:ℝ)) → t ∈ T) ∧
      (∀ t ∈ T, ∀ u ∈ T, ∃ v : ℚ, x t / x u = (v:ℝ)) ∧
      ∑ t ∈ T, (c t:ℝ) * x t = 0 := by
  classical
  let y := fun t => x t / x a
  let P := fun t => ∃ v : ℚ, y t = (v:ℝ)
  let T := S.filter P
  have hxa := (hs a ha).1
  have hta : a ∈ T := mem_filter.mpr ⟨ha,1,by simp [y,hxa.ne']⟩
  refine ⟨T,hta,filter_subset _ _,fun _ h k => mem_filter.mpr ⟨h,k⟩,?_,?_⟩
  · intro t ht u hu
    obtain ⟨m,hm⟩ := (mem_filter.mp ht).2
    obtain ⟨n,hn⟩ := (mem_filter.mp hu).2
    refine ⟨m/n,?_⟩
    rw [Rat.cast_div,← hm,← hn]
    unfold y
    rw [div_div_div_cancel_right₀ hxa.ne']
  have hw (t) (ht : t ∈ S) : ∃ n : ℚ, (y t) ^ q = n := by
    obtain ⟨m,hm⟩ := (hs t ht).2
    obtain ⟨n,hn⟩ := (hs a ha).2
    exact ⟨m/n,by rw [Rat.cast_div,← hm,← hn,div_pow]⟩
  obtain ⟨L,hL,_,hS⟩ := radical_field hq S y hw
  let z : ℝ → L := fun t => if h : t ∈ S then ⟨y t,hS t h⟩ else 0
  have hz (t) (ht : t ∈ S) : (z t:ℝ) = y t := by simp [z,ht]
  have hv : ∑ t ∈ S, c t • z t = 0 := by
    apply L.val.injective
    rw [map_sum,map_zero,← zero_div (x a),← he,sum_div]
    exact sum_congr rfl (fun t ht => by
      rw [map_zsmul,zsmul_eq_mul,show L.val.toRingHom (z t) = y t from hz t ht,mul_div_assoc])
  have htr (t) (ht : t ∈ S) :
      (Algebra.trace ℚ L (z t):ℝ) = if P t then (finrank ℚ L:ℝ) * y t else 0 := by
    by_cases h : P t
    · rw [ite_eq_left h]
      obtain ⟨n,hn⟩ := h
      have hr : z t = algebraMap ℚ L n := by
        apply L.val.injective
        rw [show L.val.toRingHom (z t) = y t from hz t ht,hn]
        simp
      rw [hr,Algebra.trace_algebraMap,nsmul_eq_mul,hn]
      push_cast
      rfl
    rw [ite_eq_right h]
    obtain ⟨n,hn⟩ := hw t ht
    rw [irrational_radical_trace (x := z t) (by
      rw [hz t ht]; exact div_pos (hs t ht).1 hxa) hq
      (show (z t:ℝ)^q = n by rw [hz t ht,hn]) (by rw [hz t ht]; exact h),Rat.cast_zero]
  have hf := congrArg (Algebra.trace ℚ L) hv
  rw [map_sum,map_zero] at hf
  have hh : (finrank ℚ L:ℝ) * ((∑ t ∈ T, (c t:ℝ) * x t) / x a) = 0 := by
    rw [← Rat.cast_zero,← hf,Rat.cast_sum,sum_div,mul_sum]
    unfold T
    rw [sum_filter]
    apply sum_congr rfl
    intro t ht
    rw [map_zsmul,zsmul_eq_mul,Rat.cast_mul,Rat.cast_intCast,htr t ht]
    unfold y
    split <;> ring
  exact (div_eq_zero_iff.mp ((mul_eq_zero.mp hh).resolve_left
    (by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := L)).ne'))).resolve_right hxa.ne'

end ATG.A
