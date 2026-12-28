module

public import ATG.B.Observers
public import Mathlib.Geometry.Convex.Cone.Pointed
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.Linarith

/-! A supporting functional for the logarithmic filtering problem. -/

@[expose] public section
noncomputable section

namespace ATG.B.Observers

open ATG.Types Finset Real Filter
open scoped Classical Topology

variable {H E : Type*} {I : H → Type*} {L : (i : H) → E → I i}
  {p q : E → ℝ} {s : ℝ} {a : (i : H) → I i → ℝ}

/-- The functional is supported on the target, has mass one and is
nonnegative on nonnegative functions of any single observation. -/
def Dual (L : (i : H) → E → I i) (q : E → ℝ) (φ : (E → ℝ) →ₗ[ℝ] ℝ) : Prop :=
  (∀ z : E → ℝ, ∀ c, (∀ e, 0 < q e → z e = c) → φ z = c) ∧
    ∀ i (v : I i → ℝ), (∀ x, 0 ≤ v x) → 0 ≤ φ (fun e => v (L i e))

def cost (q p : E → ℝ) (e : E) := log (q e) - log (p e)

variable [Fintype H]

def total (L : (i : H) → E → I i) (v : (i : H) → I i → ℝ) (e : E) :=
  ∑ i, v i (L i e)

theorem log_identity (hs : 0 < s) (h : ∀ e, p e * ∏ i, a i (L i e) = s*q e)
    (e : E) (he : 0 < q e) :
    cost q p e + total L (fun i x => -log (a i x)) e = -log s := by
  have hne := (h e).trans_ne (mul_ne_zero hs.ne' he.ne')
  have hn := right_ne_zero_of_mul hne
  have hlog := congrArg log (h e)
  rw [log_mul (left_ne_zero_of_mul hne) hn,log_prod (prod_ne_zero_iff.mp hn),
    log_mul hs.ne' he.ne'] at hlog
  unfold total cost
  rw [sum_neg_distrib]
  linarith

theorem dual_total {φ : (E → ℝ) →ₗ[ℝ] ℝ} (hφ : Dual L q φ)
    {v : (i : H) → I i → ℝ} (hv : ∀ i x, 0 ≤ v i x) : 0 ≤ φ (total L v) := by
  rw [show total L v = ∑ i, fun e => v i (L i e) by ext e; simp [total],map_sum]
  exact sum_nonneg fun i _ => hφ.2 i (v i) (hv i)

theorem dual_bound {φ : (E → ℝ) →ₗ[ℝ] ℝ} (hφ : Dual L q φ)
    (hs : 0 < s) (hf : s ∈ feasible L q p) : φ (cost q p) ≤ -log s := by
  obtain ⟨_,a,ha,h⟩ := hf
  have he := hφ.1 (cost q p + total L (fun i x => -log (a i x))) _ (log_identity hs h)
  rw [map_add] at he
  have hpos := dual_total hφ (v := fun i x => -log (a i x))
    (fun i x => neg_nonneg.mpr (log_nonpos (ha i x).1 (ha i x).2))
  exact (le_add_of_nonneg_right hpos).trans_eq he

variable [∀ i, Fintype (I i)]

/-- Multiplication by a sufficiently small exponential perturbation preserves
all test bounds if the cost direction is nonnegative at saturated entries. -/
theorem small_step (ha : ∀ i, Valid (a i)) {v : (i : H) → I i → ℝ}
    (hv : ∀ i x, a i x = 1 → 0 ≤ v i x) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i, Valid (fun x => a i x * exp (-δ * v i x)) := by
  have hδ : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  refine (hδ.and ?_).exists
  refine eventually_all.mpr fun i => eventually_all.mpr fun x => ?_
  have hl (δ : ℝ) := mul_nonneg (ha i x).1 (exp_pos (-δ * v i x)).le
  rcases (ha i x).2.eq_or_lt with h1|h1
  · exact hδ.mono fun δ hd => ⟨hl δ,(mul_le_of_le_one_right (ha i x).1
      (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd.le) (hv i x h1)))).trans (ha i x).2⟩
  have hlim : Tendsto (fun δ : ℝ => a i x * exp (-δ * v i x)) (𝓝[>] 0) (𝓝 (a i x)) := by
    have hcon : Continuous (fun δ : ℝ => a i x * exp (-δ * v i x)) :=
      continuous_const.mul (Real.continuous_exp.comp (continuous_id.neg.mul continuous_const))
    simpa using (hcon.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
  exact (hlim.eventually_lt_const h1).mono fun δ hd => ⟨hl δ,hd.le⟩

variable [Fintype E] [Nonempty H]

theorem no_improvement (hp : p ∈ laws E) (hq : q ∈ laws E)
    (hs : 0 < value L q p) (ha : ∀ i, Valid (a i))
    (h : ∀ e, p e * ∏ i, a i (L i e) = value L q p * q e)
    (v : (i : H) → I i → ℝ) (hv : ∀ i x, a i x = 1 → 0 ≤ v i x)
    (c : ℝ) (he : ∀ e, 0 < q e → total L v e = c) : 0 ≤ c := by
  obtain ⟨δ,hδ,hb⟩ := small_step ha hv
  have hnew (e) : p e * ∏ i, (a i (L i e) * exp (-δ * v i (L i e))) =
      value L q p * exp (-δ*c) * q e := by
    rw [prod_mul_distrib,← mul_assoc,h,← exp_sum,← mul_sum]
    rcases (hq.1 e).eq_or_lt with hz|hz
    · rw [← hz,mul_zero,mul_zero,zero_mul]
    rw [show (∑ i, v i (L i e)) = c from he e hz,mul_right_comm]
  have hs' := mul_pos hs (exp_pos (-δ*c))
  have hle := (optimum L q p).2
    ⟨⟨hs'.le,(mass_bound hp hq hb hnew).2⟩,_,hb,hnew⟩
  by_contra! hn
  exact (mul_lt_mul_of_pos_left (one_lt_exp_iff.mpr
    (mul_pos_of_neg_of_neg (neg_neg_of_pos hδ) hn)) hs).not_ge (by simpa using hle)

omit [Fintype E] [Nonempty H] [∀ i, Fintype (I i)] in
def profiles (L : (i : H) → E → I i) (q : E → ℝ) : Submodule ℝ (E → ℝ) where
  carrier := {z | ∃ v, ∀ e, 0 < q e → z e = total L v e}
  zero_mem' := ⟨0,by simp [total]⟩
  add_mem' := by
    rintro x y ⟨v,hv⟩ ⟨u,hu⟩
    exact ⟨v+u,fun e he => by simp [hv e he,hu e he,total,sum_add_distrib]⟩
  smul_mem' := by
    rintro c x ⟨v,hv⟩
    exact ⟨c • v,fun e he => by simp [hv e he,total,mul_sum]⟩

omit [Fintype E] [Nonempty H] [∀ i, Fintype (I i)] in
def directions (L : (i : H) → E → I i) (q : E → ℝ) (a : (i : H) → I i → ℝ) :
    PointedCone ℝ (profiles L q) where
  carrier := {z | ∃ v, (∀ i x, a i x = 1 → 0 ≤ v i x) ∧
    ∀ e, 0 < q e → z.val e = total L v e}
  zero_mem' := ⟨0,by simp,by simp [total]⟩
  add_mem' := by
    rintro x y ⟨v,hv,hv'⟩ ⟨u,hu,hu'⟩
    refine ⟨v+u,fun i j h => add_nonneg (hv i j h) (hu i j h),fun e he => ?_⟩
    simp [hv' e he,hu' e he,total,sum_add_distrib]
  smul_mem' := by
    rintro ⟨c,hc⟩ x ⟨v,hv,hv'⟩
    refine ⟨c • v,fun i j h => mul_nonneg hc (hv i j h),fun e he => ?_⟩
    change c * x.val e = total L (c • v) e
    simp [hv' e he,total,mul_sum]

omit [Fintype E] [Nonempty H] [∀ i, Fintype (I i)] in
def constants (L : (i : H) → E → I i) (q : E → ℝ) (e₀ : E) :
    Submodule ℝ (profiles L q) where
  carrier := {z | ∀ e, 0 < q e → z.val e = z.val e₀}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy e he
    exact congrArg₂ (· + ·) (hx e he) (hy e he)
  smul_mem' := by
    intro c x hx e he
    exact congrArg (c * ·) (hx e he)

omit [Fintype E] [Nonempty H] in
/-- A common constant added to all coordinates makes any direction admissible. -/
theorem shift (L : (i : H) → E → I i) (q : E → ℝ) (a : (i : H) → I i → ℝ)
    (e₀ : E) (y : profiles L q) :
    ∃ x : constants L q e₀, x.val + y ∈ directions L q a := by
  obtain ⟨v,hv⟩ := y.property
  let M := ∑ i, ∑ j, |v i j|
  have hM (i : H) (j : I i) : -v i j ≤ M := by
    calc
      _ ≤ |v i j| := neg_le_abs _
      _ ≤ ∑ k, |v i k| := single_le_sum (fun k _ => abs_nonneg (v i k)) (mem_univ j)
      _ ≤ M := single_le_sum (f := fun k => ∑ l, |v k l|)
        (fun k _ => sum_nonneg fun l _ => abs_nonneg _) (mem_univ i)
  let u := fun (i : H) (_ : I i) => M
  let x : profiles L q := ⟨total L u,u,fun _ _ => rfl⟩
  refine ⟨⟨x,fun _ _ => rfl⟩,u+v,fun i j _ => ?_,fun e he => ?_⟩
  · exact neg_le_iff_add_nonneg.mp (hM i j)
  change total L u e + y.val e = total L (u+v) e
  simp [hv e he,total,sum_add_distrib]

theorem positive_edge (hq : q ∈ laws E) : ∃ e, 0 < q e := by
  by_contra! h
  have hn := sum_nonpos (s := univ) (fun e _ => h e)
  rw [hq.2] at hn
  exact one_pos.not_ge hn

/-- The constant of an admissible constant profile is nonnegative by
optimality. Riesz extension preserves that constraint on all profiles. -/
theorem supporting (hp : p ∈ laws E) (hq : q ∈ laws E) (hs : 0 < value L q p)
    (ha : ∀ i, Valid (a i)) (h : ∀ e, p e * ∏ i, a i (L i e) = value L q p * q e) :
    ∃ φ : (E → ℝ) →ₗ[ℝ] ℝ,
      (∀ z : E → ℝ, ∀ c, (∀ e, 0 < q e → z e = c) → φ z = c) ∧
      ∀ v : (i : H) → I i → ℝ, (∀ i x, a i x = 1 → 0 ≤ v i x) → 0 ≤ φ (total L v) := by
  obtain ⟨e₀,he₀⟩ := positive_edge hq
  let f : (profiles L q) →ₗ.[ℝ] ℝ :=
    ⟨constants L q e₀,⟨⟨fun z => z.val.val e₀,fun _ _ => rfl⟩,fun _ _ => rfl⟩⟩
  have hpos : ∀ x : f.domain, x.val ∈ directions L q a → 0 ≤ f x := by
    rintro x ⟨v,hv,hv'⟩
    exact no_improvement hp hq hs ha h v hv _ fun e he =>
      (hv' e he).symm.trans (x.property e he)
  obtain ⟨g,hg,hg'⟩ := riesz_extension (directions L q a) f hpos (shift L q a e₀)
  obtain ⟨φ,hφ⟩ := g.exists_extend
  have he (x : profiles L q) : φ x.val = g x := LinearMap.congr_fun hφ x
  refine ⟨φ,fun z c hz => ?_,fun v hv => ?_⟩
  · obtain ⟨i⟩ := ‹Nonempty H›
    let u := fun (j : H) (_ : I j) => if i = j then c else 0
    let x : profiles L q := ⟨z,u,fun e hq' => by simp [total,u,hz e hq']⟩
    have hx : x ∈ constants L q e₀ := fun e he' => (hz e he').trans (hz e₀ he₀).symm
    exact (he x).trans ((hg ⟨x,hx⟩).trans (hz e₀ he₀))
  let x : profiles L q := ⟨total L v,v,fun _ _ => rfl⟩
  exact (hg' x ⟨v,hv,fun _ _ => rfl⟩).trans_eq (he x).symm

/-- The dual optimum is attained. A supporting functional vanishes on
the logarithmic costs of the optimal tests, since either sign is admissible. -/
theorem optimal_dual (hp : p ∈ laws E) (hq : q ∈ laws E) (hs : 0 < value L q p) :
    ∃ φ : (E → ℝ) →ₗ[ℝ] ℝ, Dual L q φ ∧ φ (cost q p) = -log (value L q p) := by
  obtain ⟨_,a,ha,h⟩ := (optimum L q p).1
  obtain ⟨φ,hφ,hpos⟩ := supporting hp hq hs ha h
  have hd : Dual L q φ := by
    refine ⟨hφ,fun i u hu => ?_⟩
    let v : (j : H) → I j → ℝ := Function.update 0 i u
    have hv (j) (x : I j) (_ : a j x = 1) : 0 ≤ v j x := by
      by_cases he : j = i
      · subst j
        simpa [v] using hu x
      simp [v,Function.update_of_ne he]
    have hv' : total L v = fun e => u (L i e) := by
      ext e
      unfold total
      rw [sum_eq_single i]
      · simp [v]
      · exact fun j _ he => by simp [v,Function.update_of_ne he]
      simp
    rw [← hv']
    exact hpos v hv
  let w := fun i x => -log (a i x)
  have h0 : φ (total L w) = 0 := by
    have hn := hpos (-w) (by intro i x he; simp [w,he])
    rw [show total L (-w) = -total L w by ext e; simp [total],map_neg,neg_nonneg] at hn
    exact le_antisymm hn (hpos w (by intro i x he; simp [w,he]))
  have he := hφ (cost q p + total L w) _ (log_identity hs h)
  rw [map_add,h0,add_zero] at he
  exact ⟨φ,hd,he⟩

/-- Exact logarithmic primal and dual values on the positive-value domain. -/
theorem duality (hp : p ∈ laws E) (hq : q ∈ laws E) (hs : 0 < value L q p) :
    IsLeast {t : ℝ | ∃ v : (i : H) → I i → ℝ, (∀ i x, 0 ≤ v i x) ∧
      ∀ e, 0 < q e → cost q p e + total L v e = t} (-log (value L q p)) ∧
    IsGreatest ((fun φ : (E → ℝ) →ₗ[ℝ] ℝ => φ (cost q p)) '' {φ | Dual L q φ})
      (-log (value L q p)) := by
  obtain ⟨φ,hφ,he⟩ := optimal_dual hp hq hs
  obtain ⟨_,a,ha,h⟩ := (optimum L q p).1
  refine ⟨⟨⟨fun i x => -log (a i x),fun i x => ?_,log_identity hs h⟩,?_⟩,
    ⟨⟨φ,hφ,he⟩,?_⟩⟩
  · exact neg_nonneg.mpr (log_nonpos (ha i x).1 (ha i x).2)
  · rintro t ⟨v,hv,hv'⟩
    have ht := hφ.1 (cost q p + total L v) t hv'
    rw [map_add,he] at ht
    exact (le_add_of_nonneg_right (dual_total hφ hv)).trans_eq ht
  rintro _ ⟨ψ,hψ,rfl⟩
  exact dual_bound hψ hs (optimum L q p).1

/-- A signed edge weighting as a linear functional. -/
def average (μ : E → ℝ) : (E → ℝ) →ₗ[ℝ] ℝ where
  toFun z := ∑ e, μ e * z e
  map_add' x y := by simp [mul_add,sum_add_distrib]
  map_smul' c x := by simp [mul_left_comm c,mul_sum]

theorem representation (φ : (E → ℝ) →ₗ[ℝ] ℝ) : ∃ μ : E → ℝ, φ = average μ := by
  let d (e j : E) := if j = e then (1:ℝ) else 0
  refine ⟨fun e => φ (d e),?_⟩
  apply LinearMap.ext
  intro z
  have he : z = ∑ e, z e • d e := by ext j; simp [d]
  calc
    φ z = φ (∑ e, z e • d e) := congrArg φ he
    _ = _ := by simp [map_sum,map_smul,average,mul_comm]

omit [Fintype H] [Nonempty H] in
theorem signed_iff (L : (i : H) → E → I i) (q μ : E → ℝ) :
    Dual L q (average μ) ↔
      (∀ e, q e ≤ 0 → μ e = 0) ∧ (∑ e, μ e) = 1 ∧ ∀ i x, 0 ≤ marginal (L i) μ x := by
  constructor
  · intro h
    refine ⟨fun e he => ?_,?_,fun i x => ?_⟩
    · have hz := h.1 (fun j => if j = e then 1 else 0) 0 (fun j hj => by
        have hne : j ≠ e := by rintro rfl; exact he.not_gt hj
        simp [hne])
      simpa [average] using hz
    · simpa [average] using h.1 (fun _ => 1) 1 (fun _ _ => rfl)
    simpa [average,marginal] using
      h.2 i (fun y => if y = x then 1 else 0) (fun y => by split <;> simp)
  rintro ⟨hs,hm,hn⟩
  constructor
  · intro z c hz
    change ∑ e, μ e * z e = c
    calc
      _ = ∑ e, μ e * c := by
        refine sum_congr rfl fun e _ => ?_
        rcases le_or_gt (q e) 0 with he|he
        · rw [hs e he,zero_mul,zero_mul]
        rw [hz e he]
      _ = c := by rw [← sum_mul,hm,one_mul]
  intro i u hu
  change 0 ≤ ∑ e, μ e * u (L i e)
  rw [← sum_marginal_mul]
  exact sum_nonneg fun x _ => mul_nonneg (hn i x) (hu x)

theorem signed_max (hp : p ∈ laws E) (hq : q ∈ laws E) (hs : 0 < value L q p) :
    IsGreatest ((fun μ : E → ℝ => ∑ e, μ e * cost q p e) ''
      {μ | (∀ e, q e ≤ 0 → μ e = 0) ∧ (∑ e, μ e) = 1 ∧ ∀ i x, 0 ≤ marginal (L i) μ x})
      (-log (value L q p)) := by
  obtain ⟨φ,hφ,he⟩ := optimal_dual hp hq hs
  obtain ⟨μ,rfl⟩ := representation φ
  refine ⟨⟨μ,(signed_iff L q μ).mp hφ,he⟩,?_⟩
  rintro _ ⟨ν,hν,rfl⟩
  exact dual_bound ((signed_iff L q ν).mpr hν) hs (optimum L q p).1

end ATG.B.Observers
