module

public import ATG.D.Catalyst

/-! The coordinate error is linear in each of the two covectors. -/

@[expose] public section

namespace ATG.Projective
open Matrix
noncomputable section

variable {K C U W Ω I X Y : Type*} [Field K] [AddCommGroup Ω] [Module K Ω]
variable [Fintype C] [Fintype I] [Fintype X] [Fintype U] [Fintype W]
variable [DecidableEq X] [DecidableEq Y]

/-- The slice representation, allowing an arbitrary vector space of catalyst covectors. -/
def sliceErrorBilinear (v : I → X → C → K) (y : Y → C → K)
    (R : Ω →ₗ[K] Matrix U W K) (H : I → Ω →ₗ[K] Ω)
    (A : I → Matrix (U × Y) (U × X) K) (B : I → Matrix (W × Y) (W × X) K) :
    (C → K) →ₗ[K] Ω →ₗ[K] Matrix (U × Y) (W × Y) K where
  toFun z :=
    { toFun := sliceError v y R H A B z
      map_add' := by
        intro ω η
        simp only [sliceError, slice, map_add, smul_add, ← Pi.add_def,
          blockDiagonal_add, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
        abel
      map_smul' := by
        intro c ω
        simp only [sliceError, slice, map_smul, RingHom.id_apply, smul_comm _ c, ← Pi.smul_def,
          blockDiagonal_smul, Matrix.mul_smul, Matrix.smul_mul, ← Finset.smul_sum, smul_sub] }
  map_add' := by
    intro z w
    apply LinearMap.ext
    intro ω
    change sliceError v y R H A B (z+w) ω =
      sliceError v y R H A B z ω + sliceError v y R H A B w ω
    simp only [sliceError, slice, Pi.add_apply, add_mul, Finset.sum_add_distrib, add_smul,
      ← Pi.add_def, blockDiagonal_add, Matrix.mul_add, Matrix.add_mul]
    abel
  map_smul' := by
    intro c z
    apply LinearMap.ext
    intro ω
    change sliceError v y R H A B (c • z) ω = c • sliceError v y R H A B z ω
    simp only [sliceError, slice, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum,
      mul_smul, ← Pi.smul_def, blockDiagonal_smul, Matrix.mul_smul, Matrix.smul_mul,
      ← Finset.smul_sum, smul_sub]

theorem sliceErrorBilinear_apply (v : I → X → C → K) (y : Y → C → K)
    (R : Ω →ₗ[K] Matrix U W K) (H : I → Ω →ₗ[K] Ω)
    (A : I → Matrix (U × Y) (U × X) K) (B : I → Matrix (W × Y) (W × X) K)
    (z : C → K) (ω : Ω) :
    sliceErrorBilinear v y R H A B z ω = sliceError v y R H A B z ω := rfl

end
end ATG.Projective
