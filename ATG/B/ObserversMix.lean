module

public import ATG.B.Observers
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Geometric averaging of tests with weights proportional to successful mass. -/

@[expose] public section
noncomputable section

namespace ATG.B.Observers

open ATG.Types Finset Real
open scoped Classical

variable {E U : Type*} {p q r w : E → ℝ} {s t u : ℝ}

/-- An exponent of zero ignores a branch, even when its tests vanish. -/
theorem branch_ratio {f : E → U} {a : U → ℝ} {b : E → ℝ} {α : ℝ}
    (hs : s = 0 → α = 0) (hc : SameConditional f p w)
    (h : ∀ e, p e * b e * a (f e) = s * q e) (e d : E) (hd : f e = f d) :
    (w e * b e * q d) ^ α = (w d * b d * q e) ^ α := by
  by_cases hz : s = 0
  · simp [hs hz]
  congr 1
  apply mul_left_cancel₀ hz
  calc
    _ = w e * b e * (s * q d) := by ring
    _ = p d * w e * b e * b d * a (f d) := by rw [← h]; ring
    _ = w d * b d * (s * q e) := by rw [← hc _ _ hd,← h,hd]; ring
    _ = _ := by ring

theorem weighted_branch {x b z S : ℝ} (hx : 0 ≤ x) (hu : 0 ≤ u)
    (hz : 0 ≤ z) (hs : 0 ≤ s) (hS : 0 < S) (h : s * z ≤ x * b) :
    z ^ (u*s/S) ≤ (x/s * b) ^ (u*s/S) ∧ (u*s/S)*(x/s) ≤ u*x/S := by
  rcases hs.eq_or_lt with hs | hs
  · rw [← hs]
    simpa using div_nonneg (mul_nonneg hu hx) hS.le
  constructor
  · apply rpow_le_rpow hz _ (div_nonneg (mul_nonneg hu hs.le) hS.le)
    rw [div_mul_eq_mul_div,le_div_iff₀ hs,mul_comm z]
    exact h
  · exact le_of_eq (by field_simp)

/-- Edgewise domination follows from AM--GM on the source masses divided by
branch success. A zero success has weight zero and contributes nothing. -/
theorem geometric_bound {x y b d z v S : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hb : 0 ≤ b) (hd : 0 ≤ d) (hz : 0 ≤ z) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hS : 0 < S) (he : u*s + v*t = S)
    (h : s*z ≤ x*b) (k : t*z ≤ y*d) :
    S*z ≤ (u*x + v*y) * (b ^ (u*s/S) * d ^ (v*t/S)) := by
  have ha := div_nonneg (mul_nonneg hu hs) hS.le
  have hc := div_nonneg (mul_nonneg hv ht) hS.le
  have hsum : u*s/S + v*t/S = 1 := by rw [← add_div,he,div_self hS.ne']
  obtain ⟨h1,h2⟩ := weighted_branch hx hu hz hs hS h
  obtain ⟨h3,h4⟩ := weighted_branch hy hv hz ht hS k
  have hm := geom_mean_le_arith_mean2_weighted ha hc (div_nonneg hx hs) (div_nonneg hy ht) hsum
  have h5 := hm.trans (add_le_add h2 h4)
  rw [← add_div] at h5
  have h6 := mul_le_mul h1 h3 (rpow_nonneg hz _) (rpow_nonneg (mul_nonneg (div_nonneg hx hs) hb) _)
  rw [← rpow_add_of_nonneg hz ha hc,hsum,rpow_one,
    mul_rpow (div_nonneg hx hs) hb,mul_rpow (div_nonneg hy ht) hd,
    mul_mul_mul_comm] at h6
  replace h6 := h6.trans (mul_le_mul_of_nonneg_right h5
    (mul_nonneg (rpow_nonneg hb _) (rpow_nonneg hd _)))
  rw [div_mul_eq_mul_div,le_div_iff₀ hS,mul_comm z] at h6
  exact h6

theorem factor_powers {x y b d α β : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hb : 0 ≤ b) (hd : 0 ≤ d) (ha : 0 ≤ α) (hc : 0 ≤ β) (hs : α + β = 1) :
    x * (b ^ α * d ^ β) * y = (x * b * y) ^ α * (x * d * y) ^ β := by
  have eq {z : ℝ} (hz : 0 ≤ z) : z ^ α * z ^ β = z := by
    rw [← rpow_add_of_nonneg hz ha hc,hs,rpow_one]
  rw [mul_rpow (mul_nonneg hx hb) hy,mul_rpow (mul_nonneg hx hd) hy,
    mul_rpow hx hb,mul_rpow hx hd,mul_mul_mul_comm (_ * _) _ (_ * _),
    mul_mul_mul_comm (x ^ α),eq hx,eq hy]

variable {H : Type*} [Fintype H] {I : H → Type*} {L : (i : H) → E → I i}

theorem feasible_mix (hp : ∀ e, 0 ≤ p e) (hr : ∀ e, 0 ≤ r e) (hq : ∀ e, 0 ≤ q e)
    (i : H) (hpr : SameConditional (L i) p r)
    (hs : s ∈ feasible L q p) (ht : t ∈ feasible L q r) (hu : u ∈ Set.Icc (0:ℝ) 1) :
    u*s + (1-u)*t ∈ feasible L q (fun e => u*p e + (1-u)*r e) := by
  let _ : Nonempty H := ⟨i⟩
  let v := 1-u
  let w := fun e => u*p e + v*r e
  let S := u*s + v*t
  obtain ⟨hs,a,ha,h⟩ := hs
  obtain ⟨ht,c,hc,k⟩ := ht
  have hv : 0 ≤ v := sub_nonneg.mpr hu.2
  have h0 : 0 ≤ S := add_nonneg (mul_nonneg hu.1 hs.1) (mul_nonneg hv ht.1)
  change S ∈ feasible L q w
  rcases h0.eq_or_lt with he | hS
  · rw [← he]
    exact zero_feasible
  let T := univ.erase i
  let b := fun e => ∏ j ∈ T, a j (L j e)
  let d := fun e => ∏ j ∈ T, c j (L j e)
  have hb (e) : 0 ≤ b e := (test_bounds ha L T e).1
  have hd (e) : 0 ≤ d e := (test_bounds hc L T e).1
  have h1 (e) : p e * b e * a i (L i e) = s*q e := by
    rw [mul_assoc,show b e * _ = _ from prod_erase_mul univ (fun j => a j (L j e)) (mem_univ i),h]
  have h2 (e) : r e * d e * c i (L i e) = t*q e := by
    rw [mul_assoc,show d e * _ = _ from prod_erase_mul univ (fun j => c j (L j e)) (mem_univ i),k]
  let α := u*s/S
  let β := v*t/S
  have hα : 0 ≤ α := div_nonneg (mul_nonneg hu.1 hs.1) hS.le
  have hβ : 0 ≤ β := div_nonneg (mul_nonneg hv ht.1) hS.le
  have hsum : α + β = 1 := by unfold α β; rw [← add_div,div_self hS.ne']
  have hw (e) : 0 ≤ w e := add_nonneg (mul_nonneg hu.1 (hp e)) (mul_nonneg hv (hr e))
  have hpw : SameConditional (L i) p w := by
    intro e f hL
    unfold w
    linear_combination v * hpr e f hL
  have hrw : SameConditional (L i) r w := by
    intro e f hL
    unfold w
    linear_combination -u * hpr e f hL
  let z := fun e => w e * (b e ^ α * d e ^ β)
  have hcond : SameConditional (L i) z q := by
    intro e f hL
    unfold z
    rw [factor_powers (hw e) (hq f) (hb e) (hd e) hα hβ hsum,
      factor_powers (hw f) (hq e) (hb f) (hd f) hα hβ hsum,
      branch_ratio (α := α) (by intro h0; simp [α,h0]) hpw h1 e f hL,
      branch_ratio (α := β) (by intro h0; simp [β,h0]) hrw h2 e f hL]
  have hle (e) : S * q e ≤ z e := by
    apply geometric_bound (hp e) (hr e) (hb e) (hd e) (hq e) hu.1 hv hs.1 ht.1 hS rfl
    · rw [← h1]
      exact mul_le_of_le_one_right (mul_nonneg (hp e) (hb e)) (ha i _).2
    rw [← h2]
    exact mul_le_of_le_one_right (mul_nonneg (hr e) (hd e)) (hc i _).2
  obtain ⟨g,hg,he⟩ := row_thinning hq hS.le hcond hle
  let A := fun (j : H) (x : I j) => a j x ^ α * c j x ^ β
  have hA (j) : Valid (A j) := by
    intro x
    exact ⟨mul_nonneg (rpow_nonneg (ha j x).1 _) (rpow_nonneg (hc j x).1 _),
      (mul_le_of_le_one_right (rpow_nonneg (ha j x).1 α)
        (rpow_le_one (hc j x).1 (hc j x).2 hβ)).trans (rpow_le_one (ha j x).1 (ha j x).2 hα)⟩
  have hS1 : S ≤ 1 := by
    have hle' := add_le_add (mul_le_of_le_one_right hu.1 hs.2) (mul_le_of_le_one_right hv ht.2)
    exact hle'.trans (by unfold v; linarith)
  refine ⟨⟨hS.le,hS1⟩,Function.update A i g,?_,fun e => ?_⟩
  · intro j
    by_cases hji : j = i
    · subst j
      rw [Function.update_self]
      exact hg
    rw [Function.update_of_ne hji]
    exact hA j
  have hprod : (∏ j ∈ T, Function.update A i g j (L j e)) = b e ^ α * d e ^ β := by
    calc
      _ = ∏ j ∈ T, A j (L j e) := prod_congr rfl fun j hj => by
        rw [Function.update_of_ne (mem_erase.mp hj).1]
      _ = _ := by
        unfold A
        rw [prod_mul_distrib,finsetProd_rpow _ _ (fun j _ => (ha j _).1),
          finsetProd_rpow _ _ (fun j _ => (hc j _).1)]
  rw [← prod_erase_mul _ _ (mem_univ i),Function.update_self,hprod,← mul_assoc]
  exact he e

variable [Fintype E]

/-- All leaves aim at the same labelled law. Each internal node chooses an
observer and two laws compatible on that observer's fibres. -/
inductive Tree (L : (i : H) → E → I i) (q : E → ℝ) : (E → ℝ) → ℝ → Prop where
  | leaf {p : E → ℝ} {s : ℝ} : s ∈ feasible L q p → Tree L q p s
  | split {p r : E → ℝ} {s t u : ℝ} (hp : p ∈ laws E) (hr : r ∈ laws E)
      (i : H) (h : SameConditional (L i) p r) (hu : u ∈ Set.Icc (0:ℝ) 1)
      (left : Tree L q p s) (right : Tree L q r t) :
      Tree L q (fun e => u*p e + (1-u)*r e) (u*s + (1-u)*t)

theorem tree_iff (hq : q ∈ laws E) : Tree L q p s ↔ s ∈ feasible L q p := by
  refine ⟨fun h => ?_,Tree.leaf⟩
  induction h with
  | leaf h => exact h
  | split hp hr i hc hu _ _ hs ht => exact feasible_mix hp.1 hr.1 hq.1 i hc hs ht hu

variable [Nonempty H]

theorem concave (L : (i : H) → E → I i) (hq : q ∈ laws E) (i : H) :
    MarginalConcave (L i) (value L q) :=
  fun _ hp _ hr hpr _ ht => (optimum _ _ _).2
    (feasible_mix hp.1 hr.1 hq.1 i hpr (optimum _ _ _).1 (optimum _ _ _).1 ht)

theorem sharp_coefficient (L : (i : H) → E → I i) (hp : p ∈ laws E) (hq : q ∈ laws E) :
    (∀ F : (E → ℝ) → ℝ, (∀ w ∈ laws E, 0 ≤ F w) → (∀ i, MarginalConcave (L i) F) →
      s * F q ≤ F p) ↔ s ≤ value L q p := by
  constructor
  · intro h
    simpa only [value_self,mul_one] using
      h (value L q) (fun w _ => (optimum L q w).1.1.1) (concave L hq)
  · intro hs F hF hc
    exact (mul_le_mul_of_nonneg_right hs (hF q hq)).trans
      (transfer hp hq (optimum L q p).1 hF hc)

theorem variational (L : (i : H) → E → I i) (hp : p ∈ laws E) (hq : q ∈ laws E) :
    IsLeast ((fun F : (E → ℝ) → ℝ => F p) ''
      {F | (∀ w ∈ laws E, 0 ≤ F w) ∧ (∀ i, MarginalConcave (L i) F) ∧ F q = 1})
      (value L q p) := by
  refine ⟨⟨_,⟨fun w _ => (optimum L q w).1.1.1,concave L hq,value_self L q⟩,rfl⟩,?_⟩
  rintro _ ⟨F,⟨hF,hc,h1⟩,rfl⟩
  simpa only [h1,mul_one] using transfer hp hq (optimum L q p).1 hF hc

theorem least_majorant (L : (i : H) → E → I i) (hp : p ∈ laws E) (hq : q ∈ laws E) :
    IsLeast ((fun F : (E → ℝ) → ℝ => F p) ''
      {F | (∀ w ∈ laws E, 0 ≤ F w) ∧ (∀ i, MarginalConcave (L i) F) ∧ 1 ≤ F q})
      (value L q p) := by
  refine ⟨⟨_,⟨fun w _ => (optimum L q w).1.1.1,concave L hq,(value_self L q).ge⟩,rfl⟩,?_⟩
  rintro _ ⟨F,⟨hF,hc,h1⟩,rfl⟩
  exact (le_mul_of_one_le_right (optimum L q p).1.1.1 h1).trans
    (transfer hp hq (optimum L q p).1 hF hc)

end ATG.B.Observers
