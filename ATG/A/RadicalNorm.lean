module

public import ATG.A.Probes
public import Mathlib.RingTheory.Norm.Transitivity
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-! The summands themselves are algebraic integers at rational probes.
A nonzero field norm therefore controls a sum of arbitrarily many radicals. -/

@[expose] public section
noncomputable section
namespace ATG.A
open Finset IntermediateField Module Polynomial

theorem radical_field {q : ℕ} (hq : 0 < q) (S : Finset ℝ) (y : ℝ → ℝ)
    (hy : ∀ t ∈ S, ∃ n : ℚ, y t ^ q = n) :
    ∃ L : IntermediateField ℚ ℝ, FiniteDimensional ℚ L ∧
      finrank ℚ L ≤ q ^ S.card ∧ ∀ t ∈ S, y t ∈ L := by
  induction S using Finset.induction_on with
  | empty => exact ⟨⊥,inferInstance,by simp [IntermediateField.finrank_bot],by simp⟩
  | @insert a S ha ih =>
    obtain ⟨L,hL,hd,hs⟩ := ih (fun t ht => hy t (mem_insert_of_mem ht))
    obtain ⟨n,hn⟩ := hy a (mem_insert_self _ _)
    have hm := monic_X_pow_sub_C (n:ℚ) hq.ne'
    have he : aeval (y a) ((X:ℚ[X])^q - C (n:ℚ)) = 0 := by simp [hn]
    have hi : IsIntegral ℚ (y a) := ⟨_,hm,he⟩
    have hx := IntermediateField.adjoin.finiteDimensional hi
    refine ⟨L ⊔ ℚ⟮y a⟯,inferInstance,?_,?_⟩
    · rw [card_insert_of_notMem ha,pow_succ]
      refine (finrank_sup_le _ _).trans (Nat.mul_le_mul hd ?_)
      rw [IntermediateField.adjoin.finrank hi]
      simpa only [natDegree_X_pow_sub_C] using natDegree_le_natDegree (minpoly.min ℚ _ hm he)
    intro t ht
    rcases mem_insert.mp ht with rfl|h
    · exact le_sup_right (a := L) (b := ℚ⟮y t⟯) (mem_adjoin_simple_self ℚ (y t))
    exact le_sup_left (a := L) (b := ℚ⟮y a⟯) (hs t h)

theorem integral_norm_floor {L : IntermediateField ℚ ℝ} [FiniteDimensional ℚ L]
    {x : L} (hx : IsIntegral ℤ x) (hn : x ≠ 0) :
    1 ≤ ‖(algebraMap ℚ ℂ) (Algebra.norm ℚ x)‖ := by
  obtain ⟨z,hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_norm ℚ hx)
  have hne : z ≠ 0 := fun h => (Algebra.norm_ne_zero_iff.mpr hn)
    (hz.symm.trans (by rw [h,map_zero]))
  rw [← hz,← IsScalarTower.algebraMap_apply,eq_intCast]
  rw [show (z:ℂ) = ((z:ℝ):ℂ) by simp,Complex.norm_real,Real.norm_eq_abs]
  exact_mod_cast Int.one_le_abs hne

theorem norm_product_floor {L : IntermediateField ℚ ℝ} [FiniteDimensional ℚ L]
    {x : L} (hx : IsIntegral ℤ x) (hn : x ≠ 0) {C : ℝ}
    (hb : ∀ σ : L →ₐ[ℚ] ℂ, ‖σ x‖ ≤ C) :
    1 ≤ |(x:ℝ)| * C ^ (finrank ℚ L - 1) := by
  classical
  let e : L →ₐ[ℚ] ℂ := (IsScalarTower.toAlgHom ℚ ℝ ℂ).comp L.val
  have he : ‖e x‖ = |(x:ℝ)| := (Complex.norm_real (x:ℝ)).trans (Real.norm_eq_abs _)
  have h := integral_norm_floor hx hn
  rw [Algebra.norm_eq_prod_embeddings,norm_prod,← mul_prod_erase _ _ (mem_univ e),he] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have hh := prod_le_prod₀ (s := univ.erase e) (fun i _ => norm_nonneg (i x))
    (fun i _ => hb i)
  simpa [card_erase_of_mem,AlgHom.card] using hh

theorem radical_norm_bound {q : ℕ} (hq : 0 < q) (S : Finset ℝ) (y : ℝ → ℝ)
    (hy : ∀ t ∈ S, ∃ n : ℤ, y t ^ q = n) (hn : ∑ t ∈ S, y t ≠ 0)
    {C : ℝ} (hc : 1 ≤ C) (hb : ∑ t ∈ S, |y t| ≤ C) :
    1 ≤ |∑ t ∈ S, y t| * C ^ (q ^ S.card - 1) := by
  obtain ⟨L,hL,hd,hs⟩ := radical_field hq S y (by
    intro t ht
    obtain ⟨n,hn⟩ := hy t ht
    exact ⟨n,by simpa using hn⟩)
  let z : ℝ → L := fun t => if h : t ∈ S then ⟨y t,hs t h⟩ else 0
  have hz (t) (h : t ∈ S) : (z t:ℝ) = y t := by simp [z,h]
  have hp (t) (h : t ∈ S) : ∃ n : ℤ, (z t) ^ q = n ∧ (y t) ^ q = n := by
    obtain ⟨n,he⟩ := hy t h
    exact ⟨n,Subtype.ext (by simp [hz t h,he]),he⟩
  have hi : IsIntegral ℤ (∑ t ∈ S, z t) := by
    apply IsIntegral.sum
    intro t h
    apply IsIntegral.of_pow hq
    obtain ⟨n,he,_⟩ := hp t h
    rw [he]
    exact isIntegral_intCast _
  have he : ((∑ t ∈ S, z t : L):ℝ) = ∑ t ∈ S, y t := by
    change L.val (∑ t ∈ S, z t) = _
    rw [map_sum]
    exact sum_congr rfl hz
  have hx : ∑ t ∈ S, z t ≠ 0 := fun h => hn (he.symm.trans (by simp [h]))
  rw [← he]
  refine (norm_product_floor hi hx ?_).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hc (Nat.sub_le_sub_right hd 1)) (abs_nonneg _))
  intro σ
  rw [map_sum]
  apply (norm_sum_le _ _).trans
  apply le_trans _ hb
  apply sum_le_sum
  intro t h
  obtain ⟨n,h₁,h₂⟩ := hp t h
  apply (pow_le_pow_iff_left₀ (norm_nonneg _) (abs_nonneg _) hq.ne').mp
  rw [← norm_pow,← map_pow,h₁,map_intCast,← abs_pow,h₂]
  rw [show (n:ℂ) = ((n:ℝ):ℂ) by simp,Complex.norm_real,Real.norm_eq_abs]

theorem rational_norm_bound {p q : ℕ} (hq : 0 < q) (hp : p ≤ q)
    (S : Finset ℝ) (c : ℝ → ℤ)
    (hd : ∀ t ∈ S, 0 < t ∧ t ≤ 1 ∧ c t ≠ 0 ∧ ∃ r : ℤ, (c t:ℝ) * t = r)
    (hn : ∑ t ∈ S, (c t:ℝ) * t ^ ((p:ℝ)/q) ≠ 0) :
    1 ≤ |∑ t ∈ S, (c t:ℝ) * t ^ ((p:ℝ)/q)| *
      (1 + ∑ t ∈ S, |(c t:ℝ)|) ^ (q ^ S.card - 1) := by
  refine radical_norm_bound hq S _ ?_ hn (le_add_of_nonneg_right (by positivity)) ?_
  · intro t ht
    obtain ⟨ht',_,_,r,hr⟩ := hd t ht
    refine ⟨c t ^ (q-p) * r ^ p,?_⟩
    push_cast
    rw [mul_pow,← Real.rpow_mul_natCast ht'.le,
      div_mul_cancel₀ _ (by exact_mod_cast hq.ne'),Real.rpow_natCast,← hr,mul_pow,
      ← mul_assoc,← pow_add,Nat.sub_add_cancel hp]
  apply le_trans _ (le_add_of_nonneg_left zero_le_one)
  apply sum_le_sum
  intro t ht
  obtain ⟨ht',ht'',_⟩ := hd t ht
  rw [abs_mul,abs_of_pos (Real.rpow_pos_of_pos ht' _)]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.rpow_le_one ht'.le ht'' (by positivity))

end ATG.A
