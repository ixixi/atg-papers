module

public import ATG.Cancellation.BlockAdjoints
public import ATG.Cancellation.Probe

/-! A central projection acts on a whole projective direction at once. -/

@[expose] public section
noncomputable section
namespace ATG.Cancellation

open scoped TensorProduct Classical

variable {𝕜 V A B C : Type} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V]
  [AddCommGroup A] [Module 𝕜 A] [AddCommGroup B] [Module 𝕜 B]
  [AddCommGroup C] [Module 𝕜 C]

def onLine (𝕜 : Type) [Field 𝕜] [Module 𝕜 V] (x z : V) : Prop :=
  ∃ t : 𝕜, x = t • z

theorem onLine_scale {x y z : V} {t : 𝕜} (hx : x ≠ 0) (he : x = t • y) :
    onLine 𝕜 x z ↔ onLine 𝕜 y z := by
  have ht : t ≠ 0 := by intro h; simp [he,h] at hx
  constructor
  · rintro ⟨u,hu⟩
    exact ⟨t⁻¹ * u,by rw [mul_smul, ← hu, he, inv_smul_smul₀ ht]⟩
  · rintro ⟨u,hu⟩
    exact ⟨t * u,by rw [mul_smul, ← hu, he]⟩

theorem onLine_of_tmul {x y : V} {a b : C} (ha : a ≠ 0)
    (h : x ⊗ₜ[𝕜] a = y ⊗ₜ[𝕜] b) : onLine 𝕜 x y := by
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one 𝕜 ha
  exact ⟨l b,by simpa [hl] using congrArg (contractRight l) h⟩

def lineGate (x z : V) (p : Module.End 𝕜 A) : Module.End 𝕜 A :=
  if onLine 𝕜 x z then p else 0

variable {R : A →ₗ[𝕜] B →ₗ[𝕜] C} {p : Module.End 𝕜 A}

/-- Each pair of opposite blocks satisfies a scaled adjoint identity. -/
theorem central_gate {x y : V} (hx : x ≠ 0) (hy : y ≠ 0) (hp : CentralProj R p)
    (F : Module.End 𝕜 A) (G : Module.End 𝕜 B)
    (h : ∀ a b, x ⊗ₜ[𝕜] R (F a) b = y ⊗ₜ[𝕜] R a (G b))
    (z : V) (a : A) (b : B) :
    x ⊗ₜ[𝕜] R (lineGate x z p (F a)) b = y ⊗ₜ[𝕜] R (lineGate y z p a) (G b) := by
  by_cases hd : onLine 𝕜 x y
  · obtain ⟨t,ht⟩ := hd
    unfold lineGate
    rw [onLine_scale hx ht]
    split
    · have had : AdjointPair R (t • F) G := by
        intro u v
        apply column_injective (𝕜 := 𝕜) hy
        change y ⊗ₜ[𝕜] R ((t • F) u) v = y ⊗ₜ[𝕜] R u (G v)
        simpa only [LinearMap.smul_apply, map_smul, ht, TensorProduct.smul_tmul] using h u v
      rw [ht, TensorProduct.smul_tmul]
      have he := hp.2.2 _ _ had a b
      simp only [LinearMap.smul_apply, map_smul] at he
      rw [he]
    · simp
  · have hz (u : A) (v : B) : R (F u) v = 0 := by
      by_contra hn
      exact hd (onLine_of_tmul hn (h u v))
    have hz' (u : A) (v : B) : y ⊗ₜ[𝕜] R u (G v) = 0 := by
      rw [← h, hz, TensorProduct.tmul_zero]
    obtain ⟨q,hq⟩ := hp.1
    rw [hz']
    unfold lineGate
    split
    · rw [hq,hz,TensorProduct.tmul_zero]
    · simp

variable {I : Type} {X : I → V}

def linePlace (X : I → V) (z : V) (p : Module.End 𝕜 A) : Module.End 𝕜 (I → A) :=
  LinearMap.pi (fun i => (lineGate (X i) z p).comp (LinearMap.proj i))

theorem linePlace_apply (X : I → V) (z : V) (p : Module.End 𝕜 A) (a : I → A) (i : I) :
    linePlace X z p a i = lineGate (X i) z p (a i) := rfl

theorem linePlace_single [DecidableEq I] (X : I → V) (z : V) (p : Module.End 𝕜 A) (i : I) (a : A) :
    linePlace X z p (Pi.single i a) = Pi.single i (lineGate (X i) z p a) := by
  ext j
  by_cases h : j = i
  · simp [h,linePlace_apply]
  · simp [linePlace_apply, Pi.single_eq_of_ne h]

theorem central_linePlace [Fintype I] (hX : ∀ i, X i ≠ 0) (hp : CentralProj R p) (z : V) :
    CentralProj (mixed X R) (linePlace X z p) := by
  obtain ⟨q,hq⟩ := hp.1
  refine ⟨⟨linePlace X z q, fun a b => ?_⟩, fun a b => ?_, fun F G hFG a b => ?_⟩
  · rw [mixed_apply, mixed_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [linePlace_apply, lineGate]
    split
    · rw [hq]
    · simp
  · rw [mixed_apply, mixed_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [linePlace_apply, lineGate]
    split
    · rw [hp.2.1]
    · simp
  · conv => lhs; rw [← Finset.univ_sum_single a, ← Finset.univ_sum_single b]
    conv => rhs; rw [← Finset.univ_sum_single a, ← Finset.univ_sum_single b]
    simp only [map_sum,LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [mixed_single_right, linePlace_apply, linePlace_single, mixed_single_left]
    refine central_gate (hX j) (hX i) hp
      ((LinearMap.proj j).comp (F.comp (LinearMap.single 𝕜 (fun _ : I => A) i)))
      ((LinearMap.proj i).comp (G.comp (LinearMap.single 𝕜 (fun _ : I => B) j))) ?_ z (a i) (b j)
    intro u v
    have he := hFG (Pi.single i u) (Pi.single j v)
    rw [mixed_single_right, mixed_single_left] at he
    exact he

end ATG.Cancellation
