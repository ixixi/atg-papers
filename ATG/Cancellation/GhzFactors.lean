module

public import ATG.Cancellation.GhzSlice
public import Mathlib.Algebra.Polynomial.Roots

/-! Recover a single relabelling from all scalar contractions. Multiplicities are retained. -/

@[expose] public section
noncomputable section
namespace ATG.Cancellation.Slices

open Module Polynomial

variable {I V : Type} [Fintype I] [AddCommGroup V] [Module ℂ V]

theorem product_roots (z : I → ℂ) :
    (∏ i, (X - C (z i))).roots = Finset.univ.val.map z := by
  rw [Finset.prod_eq_multiset_prod]
  simpa [Multiset.map_map,Function.comp_def] using
    roots_multiset_prod_X_sub_C (Finset.univ.val.map z)

theorem perm_of_products {r : ℕ} (hr : 0 < r) (x y : I → ℂ)
    (h : ∀ t : ℂ, (∏ i, (t - x i)) ^ r = (∏ i, (t - y i)) ^ r) :
    ∃ σ : Equiv.Perm I, ∀ i, x i = y (σ i) := by
  classical
  have he : (∏ i, (X - C (x i))) ^ r = (∏ i, (X - C (y i))) ^ r := by
    apply Polynomial.funext
    intro t
    simpa only [eval_pow,eval_prod,eval_sub,eval_X,eval_C] using h t
  have hm := congrArg Polynomial.roots he
  rw [roots_pow, roots_pow, product_roots, product_roots] at hm
  have hc (z : ℂ) : Fintype.card {i // x i = z} = Fintype.card {i // y i = z} := by
    have hc' := congrArg (Multiset.count z) hm
    rw [Multiset.count_nsmul,Multiset.count_nsmul,Multiset.count_map,Multiset.count_map] at hc'
    rw [Fintype.card_subtype,Fintype.card_subtype]
    simpa [Finset.card,eq_comm] using Nat.eq_of_mul_eq_mul_left hr hc'
  let e := fun z => Fintype.equivOfCardEq (hc z)
  exact ⟨Equiv.ofFiberEquiv e,fun i => (Equiv.ofFiberEquiv_map e i).symm⟩

theorem perm_of_normalized {r : ℕ} (hr : 0 < r) (u v : I → V)
    (d : Dual ℂ V) (hu : ∀ i, d (u i) = 1) (hv : ∀ i, d (v i) = 1)
    (h : ∀ l : Dual ℂ V, (∏ i, l (u i)) ^ r = (∏ i, l (v i)) ^ r) :
    ∃ σ : Equiv.Perm I, ∀ i, u i = v (σ i) := by
  let J := {p : I × I // u p.1 ≠ v p.2}
  obtain ⟨l,hl⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℂ)
    (fun j : J => u j.val.1 - v j.val.2) (fun j => sub_ne_zero.mpr j.property)
  obtain ⟨σ,hσ⟩ := perm_of_products hr (l ∘ u) (l ∘ v)
    (fun t => by simpa [hu,hv,Function.comp_def] using h (t • d - l))
  refine ⟨σ,fun i => ?_⟩
  by_contra he
  apply hl ⟨(i,σ i),he⟩
  rw [map_sub,sub_eq_zero]
  exact hσ i

theorem perm_of_cross {r : ℕ} (hr : 0 < r) (u v : I → V)
    (hu : ∀ i, u i ≠ 0) (hv : ∀ i, v i ≠ 0)
    (h : ∀ l d : Dual ℂ V, (∏ i, l (u i)) ^ r * (∏ i, d (v i)) ^ r =
        (∏ i, l (v i)) ^ r * (∏ i, d (u i)) ^ r) :
    ∃ (σ : Equiv.Perm I) (c : I → ℂ), (∀ i, c i ≠ 0) ∧ ∀ i, c i • u i = v (σ i) := by
  obtain ⟨d,hd⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℂ)
    (Sum.elim u v) (by rintro (i|i); exact hu i; exact hv i)
  have hn (i : I) : d (u i) ≠ 0 := hd (.inl i)
  have hk (i : I) : d (v i) ≠ 0 := hd (.inr i)
  have ep (z : I → V) (l : Dual ℂ V) :
      (∏ i, l ((d (z i))⁻¹ • z i)) ^ r = (∏ i, l (z i)) ^ r / (∏ i, d (z i)) ^ r := by
    simp [Finset.prod_mul_distrib,div_eq_inv_mul,mul_pow]
  obtain ⟨σ,hσ⟩ := perm_of_normalized hr
    (fun i => (d (u i))⁻¹ • u i) (fun i => (d (v i))⁻¹ • v i) d
    (fun i => by simp [hn i]) (fun i => by simp [hk i]) (fun l => by
      rw [ep,ep]
      exact (div_eq_div_iff
        (pow_ne_zero r (Finset.prod_ne_zero_iff.mpr (fun i _ => hn i)))
        (pow_ne_zero r (Finset.prod_ne_zero_iff.mpr (fun i _ => hk i)))).mpr (h l d))
  refine ⟨σ,fun i => d (v (σ i)) * (d (u i))⁻¹,
    fun i => mul_ne_zero (hk _) (inv_ne_zero (hn i)),fun i => ?_⟩
  rw [mul_smul,hσ i,smul_inv_smul₀ (hk _)]

end ATG.Cancellation.Slices
