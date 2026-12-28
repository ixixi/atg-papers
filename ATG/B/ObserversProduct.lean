module

public import ATG.B.ObserversDual
import Mathlib.Tactic.Linarith

/-! Joint tests on independent instances and cancellation of an unchanged law. -/

@[expose] public section
noncomputable section

namespace ATG.B.Observers

open ATG.Types Finset Real

variable {H E D : Type*} {I J : H → Type*}
  {L : (i : H) → E → I i} {R : (i : H) → D → J i}
  {p q : E → ℝ} {p' q' : D → ℝ} {s t : ℝ}

def pair (L : (i : H) → E → I i) (R : (i : H) → D → J i)
    (i : H) (e : E × D) : I i × J i := (L i e.1,R i e.2)

def independent (p : E → ℝ) (p' : D → ℝ) (e : E × D) := p e.1 * p' e.2

/-- The product functional acts by successive evaluation. -/
def tensor (φ : (E → ℝ) →ₗ[ℝ] ℝ) (ψ : (D → ℝ) →ₗ[ℝ] ℝ) :
    (E × D → ℝ) →ₗ[ℝ] ℝ where
  toFun z := φ (fun e => ψ (fun d => z (e,d)))
  map_add' z w := by
    change φ (fun e => ψ ((fun d => z (e,d)) + (fun d => w (e,d)))) = _
    simp only [map_add]
    exact map_add φ (fun e => ψ (fun d => z (e,d))) (fun e => ψ (fun d => w (e,d)))
  map_smul' c z := by
    change φ (fun e => ψ (c • (fun d => z (e,d)))) = _
    simp only [map_smul]
    exact map_smul φ c (fun e => ψ (fun d => z (e,d)))

variable {φ : (E → ℝ) →ₗ[ℝ] ℝ} {ψ : (D → ℝ) →ₗ[ℝ] ℝ}

theorem dual_tensor (hφ : Dual L q φ) (hψ : Dual R q' ψ) :
    Dual (pair L R) (independent q q') (tensor φ ψ) := by
  constructor
  · intro z c hz
    exact hφ.1 _ c fun e he => hψ.1 _ c fun d hd => hz (e,d) (mul_pos he hd)
  · intro i v hv
    exact hφ.2 i (fun x => ψ (fun d => v (x,R i d)))
      (fun x => hψ.2 i (fun y => v (x,y)) fun y => hv _)

theorem tensor_sum (hφ : Dual L q φ) (hψ : Dual R q' ψ) (x : E → ℝ) (y : D → ℝ) :
    tensor φ ψ (fun z => x z.1 + y z.2) = φ x + ψ y := by
  have he (e : E) : ψ (fun d => x e + y d) = x e + ψ y :=
    (map_add ψ (fun _ => x e) y).trans (congrArg (· + ψ y) (hψ.1 _ _ (fun _ _ => rfl)))
  change φ (fun e => ψ (fun d => x e + y d)) = _
  simp only [he]
  exact (map_add φ x (fun _ => ψ y)).trans (congrArg (φ x + ·) (hφ.1 _ _ (fun _ _ => rfl)))

variable [Fintype E] [Fintype D]

theorem independent_law (hp : p ∈ laws E) (hp' : p' ∈ laws D) :
    independent p p' ∈ laws (E × D) := by
  refine ⟨fun e => mul_nonneg (hp.1 _) (hp'.1 _),?_⟩
  simp only [Fintype.sum_prod_type,independent,← mul_sum,hp'.2,mul_one,hp.2]

variable [Fintype H]

omit [Fintype E] [Fintype D] in
theorem feasible_product (hs : s ∈ feasible L q p) (ht : t ∈ feasible R q' p') :
    s*t ∈ feasible (pair L R) (independent q q') (independent p p') := by
  obtain ⟨hs,a,ha,h⟩ := hs
  obtain ⟨ht,b,hb,k⟩ := ht
  refine ⟨⟨mul_nonneg hs.1 ht.1,(mul_le_of_le_one_right hs.1 ht.2).trans hs.2⟩,
    fun i z => a i z.1 * b i z.2,fun i z => ⟨mul_nonneg (ha i _).1 (hb i _).1,
      (mul_le_of_le_one_right (ha i _).1 (hb i _).2).trans (ha i _).2⟩,fun z => ?_⟩
  simp only [independent,pair,prod_mul_distrib]
  rw [mul_mul_mul_comm,h,k,mul_mul_mul_comm]

theorem support_source (hp : p ∈ laws E) (hs : 0 < s)
    (hf : s ∈ feasible L q p) (e : E) (he : 0 < q e) : 0 < p e := by
  obtain ⟨_,a,_,h⟩ := hf
  exact lt_of_le_of_ne (hp.1 e) (left_ne_zero_of_mul
    ((h e).trans_ne (mul_ne_zero hs.ne' he.ne'))).symm

theorem tensor_cost (hp : p ∈ laws E) (hp' : p' ∈ laws D)
    (hφ : Dual L q φ) (hψ : Dual R q' ψ) (hs : 0 < s) (ht : 0 < t)
    (hf : s ∈ feasible L q p) (hg : t ∈ feasible R q' p') :
    tensor φ ψ (cost (independent q q') (independent p p')) = φ (cost q p) + ψ (cost q' p') := by
  let x := cost (independent q q') (independent p p')
  let y := fun z : E × D => cost q p z.1 + cost q' p' z.2
  have h : tensor φ ψ (x - y) = 0 := by
    change φ (fun e => ψ (fun d => (x - y) (e,d))) = 0
    refine hφ.1 _ _ fun e he => hψ.1 _ _ fun d hd => ?_
    simp only [Pi.sub_apply,x,y,cost,independent,log_mul he.ne' hd.ne',
      log_mul (support_source hp hs hf e he).ne' (support_source hp' ht hg d hd).ne']
    ring
  rw [map_sub,sub_eq_zero] at h
  exact h.trans (tensor_sum hφ hψ _ _)

variable [Nonempty H]

/-- Freeze the other instance at a target edge. Its source mass need only
be nonnegative at the outset. The test equations force strict positivity. -/
theorem freeze (hp : p ∈ laws E) (hq : q ∈ laws E)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 < v) (hs : 0 < s)
    {a : (i : H) → I i → ℝ} (ha : ∀ i, Valid (a i))
    (h : ∀ e, p e * u * ∏ i, a i (L i e) = s * (q e * v)) : 0 < value L q p := by
  obtain ⟨e,he⟩ := positive_edge hq
  have hn : 0 < u := lt_of_le_of_ne hu (right_ne_zero_of_mul (left_ne_zero_of_mul
    ((h e).trans_ne (mul_ne_zero hs.ne' (mul_ne_zero he.ne' hv.ne'))))).symm
  have ht := div_pos (mul_pos hs hv) hn
  have h' (e) : p e * ∏ i, a i (L i e) = s*v/u*q e := by
    rw [div_mul_eq_mul_div,eq_div_iff hn.ne',mul_right_comm,h]
    ring
  exact ht.trans_le ((optimum L q p).2 ⟨⟨ht.le,(mass_bound hp hq ha h').2⟩,a,ha,h'⟩)

theorem product_positive (hp : p ∈ laws E) (hq : q ∈ laws E)
    (hp' : p' ∈ laws D) (hq' : q' ∈ laws D) (hs : 0 < s)
    (hf : s ∈ feasible (pair L R) (independent q q') (independent p p')) :
    0 < value L q p ∧ 0 < value R q' p' := by
  obtain ⟨_,a,ha,h⟩ := hf
  obtain ⟨d,hd⟩ := positive_edge hq'
  obtain ⟨e,he⟩ := positive_edge hq
  constructor
  · exact freeze hp hq (hp'.1 d) hd hs (a := fun i x => a i (x,R i d))
      (fun i _ => ha i _) (fun z => h (z,d))
  apply freeze hp' hq' (hp.1 e) he hs (a := fun i y => a i (L i e,y)) (fun i _ => ha i _)
  intro z
  rw [mul_comm (p' z),mul_comm (q' z)]
  exact h (e,z)

variable [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]

/-- No restriction on how an observer uses its pair of observations. -/
theorem multiplicative (L : (i : H) → E → I i) (R : (i : H) → D → J i)
    (hp : p ∈ laws E) (hq : q ∈ laws E) (hp' : p' ∈ laws D) (hq' : q' ∈ laws D) :
    value (pair L R) (independent q q') (independent p p') = value L q p * value R q' p' := by
  have hu := (optimum L q p).1
  have hv := (optimum R q' p').1
  have hw := optimum (pair L R) (independent q q') (independent p p')
  refine le_antisymm ?_ (hw.2 (feasible_product hu hv))
  rcases hw.1.1.1.eq_or_lt with hz|hs
  · rw [← hz]
    exact mul_nonneg hu.1.1 hv.1.1
  obtain ⟨hs₁,hs₂⟩ := product_positive hp hq hp' hq' hs hw.1
  obtain ⟨φ,hφ,h1⟩ := optimal_dual hp hq hs₁
  obtain ⟨ψ,hψ,h2⟩ := optimal_dual hp' hq' hs₂
  have he := dual_bound (dual_tensor hφ hψ) hs hw.1
  rw [tensor_cost hp hp' hφ hψ hs₁ hs₂ hu hv,h1,h2] at he
  apply (log_le_log_iff hs (mul_pos hs₁ hs₂)).mp
  rw [log_mul hs₁.ne' hs₂.ne']
  linarith

theorem catalyst (L : (i : H) → E → I i) (R : (i : H) → D → J i)
    (hp : p ∈ laws E) (hq : q ∈ laws E) (hr : p' ∈ laws D) :
    value (pair L R) (independent q p') (independent p p') = value L q p := by
  rw [multiplicative L R hp hq hr hr,value_self,mul_one]

end ATG.B.Observers
