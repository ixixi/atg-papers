module

public import ATG.Cancellation.DegStabilizer
public import ATG.Cancellation.BlockAdjoints

/-! The stabilizer dimension on the three effective spaces of the catalyst. -/

@[expose] public section
noncomputable section
namespace ATG.Cancellation

open Module
open scoped TensorProduct

variable {I V A B C : Type}
  [AddCommGroup V] [Module ℂ V] [AddCommGroup A] [Module ℂ A]
  [AddCommGroup B] [Module ℂ B] [AddCommGroup C] [Module ℂ C]
  (X : I → V) (R : A →ₗ[ℂ] B →ₗ[ℂ] C)

/-- The input radicals vanish and the values span the output. -/
def Concise : Prop :=
  (∀ a, (∀ b, R a b = 0) → a = 0) ∧ (∀ b, (∀ a, R a b = 0) → b = 0) ∧
    thirdSupport R LinearMap.id = ⊤

/-- Projection of the infinitesimal stabilizer to the third leg. -/
def thirdProjection : LinearMap.ker (tangent R) →ₗ[ℂ] End ℂ C where
  toFun g := g.val.2.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem output_ext {D : Type} [AddCommGroup D] [Module ℂ D]
    (hs : thirdSupport R LinearMap.id = ⊤) {p q : C →ₗ[ℂ] D}
    (h : ∀ a b, p (R a b) = q (R a b)) : p = q := by
  apply LinearMap.ext
  intro c
  have hc : c ∈ thirdSupport R LinearMap.id := by rw [hs]; exact Submodule.mem_top
  induction hc using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨a, b, rfl⟩ := hz
    exact h a b
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | smul t x _ hx => simp [hx]

/-- Send the output variation S to its corresponding input effect −S ∘ R. -/
def outputEffect : LinearMap.range (thirdProjection R) →ₗ[ℂ] effects R where
  toFun S := ⟨-(R.compr₂ S.val), by
    obtain ⟨g, hg⟩ := S.property
    rw [← hg]
    exact ⟨g.val, g.property, eq_neg_of_add_eq_zero_left (LinearMap.mem_ker.mp g.property)⟩⟩
  map_add' _ _ := by apply Subtype.ext; ext; simp [add_comm]
  map_smul' _ _ := by apply Subtype.ext; ext; simp

def effectEquiv (hs : thirdSupport R LinearMap.id = ⊤) :
    LinearMap.range (thirdProjection R) ≃ₗ[ℂ] effects R :=
  LinearEquiv.ofBijective (outputEffect R) (by
    constructor
    · intro S T h
      apply Subtype.ext
      apply output_ext R hs
      intro a b
      exact neg_injective (LinearMap.congr_fun
        (LinearMap.congr_fun (congrArg Subtype.val h) a) b)
    · rintro ⟨_, g, hg, rfl⟩
      refine ⟨⟨thirdProjection R ⟨g, hg⟩, ⟨⟨g, hg⟩, rfl⟩⟩, Subtype.ext ?_⟩
      exact (eq_neg_of_add_eq_zero_left (LinearMap.mem_ker.mp hg)).symm)

theorem inputs_range :
    LinearMap.range ((onInputs R).comp (LinearMap.ker (tangent R)).subtype) = effects R := by
  rw [LinearMap.range_comp, Submodule.range_subtype]
  rfl

theorem inputs_ker (hs : thirdSupport R LinearMap.id = ⊤) :
    LinearMap.ker ((onInputs R).comp (LinearMap.ker (tangent R)).subtype) =
      LinearMap.ker (thirdProjection R) := by
  ext g
  rw [LinearMap.mem_ker, LinearMap.mem_ker]
  change onInputs R g.val = 0 ↔ g.val.2.2 = 0
  rw [eq_neg_of_add_eq_zero_left (LinearMap.mem_ker.mp g.property), neg_eq_zero]
  constructor
  · intro h
    exact output_ext R hs (fun a b => LinearMap.congr_fun (LinearMap.congr_fun h a) b)
  · intro h
    ext a b
    simp [h]

theorem input_effect_zero (g : LinearMap.ker (thirdProjection R)) (a : A) (b : B) :
    R (g.val.val.1 a) b + R a (g.val.val.2.1 b) = 0 := by
  have hs : g.val.val.2.2 = 0 := LinearMap.mem_ker.mp g.property
  have h := LinearMap.congr_fun (LinearMap.congr_fun
    (LinearMap.mem_ker.mp g.val.property) a) b
  simpa only [tangent_apply, hs, LinearMap.zero_apply, add_zero] using h

/-- Place one element of the projection kernel independently at each label. -/
def putDiagonal : (I → LinearMap.ker (thirdProjection R)) →ₗ[ℂ]
    Changes (I → A) (I → B) (V ⊗[ℂ] C) where
  toFun f := (LinearMap.pi (fun i => (f i).val.val.1.comp (LinearMap.proj i)),
    LinearMap.pi (fun i => (f i).val.val.2.1.comp (LinearMap.proj i)), 0)
  map_add' _ _ := Prod.ext rfl (Prod.ext rfl (add_zero _).symm)
  map_smul' c _ := Prod.ext rfl (Prod.ext rfl (smul_zero c).symm)

theorem putDiagonal_injective :
    Function.Injective (putDiagonal (I := I) (V := V) R) := by
  intro f g h
  funext i
  apply Subtype.ext
  apply Subtype.ext
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · apply LinearMap.ext
    intro a
    exact congrArg (fun t => t.1 (fun _ => a) i) h
  · apply LinearMap.ext
    intro b
    exact congrArg (fun t => t.2.1 (fun _ => b) i) h
  · have hf : (f i).val.val.2.2 = 0 := LinearMap.mem_ker.mp (f i).property
    exact hf.trans (LinearMap.mem_ker.mp (g i).property).symm

variable [Fintype I] [DecidableEq I]

theorem by_diagonal (P : End ℂ (I → A))
    (h : ∀ i j, i ≠ j → ∀ a, P (Pi.single i a) j = 0) :
    LinearMap.pi (fun i => (diagAt i P).comp (LinearMap.proj i)) = P := by
  apply LinearMap.pi_ext
  intro i a
  funext j
  by_cases hij : i = j
  · subst j
    simp
  · simp [Pi.single_eq_of_ne (Ne.symm hij), h i j hij a]

theorem diagonal_range_le (hx : Simple X) :
    LinearMap.range (putDiagonal (I := I) (V := V) R) ≤
      LinearMap.range (Stab.residual X R hx) := by
  rintro _ ⟨f, rfl⟩
  let g := putDiagonal (I := I) (V := V) R f
  have hg : g ∈ LinearMap.ker (tangent (mixed X R)) := by
    rw [LinearMap.mem_ker]
    apply LinearMap.ext; intro a; apply LinearMap.ext; intro b
    rw [tangent_apply, mixed_apply, mixed_apply]
    change _ + _ + 0 = 0
    rw [add_zero, ← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro i _
    rw [← TensorProduct.tmul_add]
    exact (congrArg (TensorProduct.mk ℂ V C (X i))
      (input_effect_zero R (f i) (a i) (b i))).trans (map_zero _)
  refine ⟨⟨⟨g, hg⟩, ?_⟩, rfl⟩
  rw [LinearMap.mem_ker]
  funext q
  apply Subtype.ext
  change Stab.diag R q.out g = 0
  ext a b
  simpa [Stab.diag_apply, g, putDiagonal] using input_effect_zero R (f q.out) a b

theorem residual_eq_diagonal (hx : Simple X) (hspan : Submodule.span ℂ (Set.range X) = ⊤)
    (hr : Concise R) :
    LinearMap.range (Stab.residual X R hx) =
      LinearMap.range (putDiagonal (I := I) (V := V) R) := by
  refine le_antisymm ?_ (diagonal_range_le X R hx)
  rintro _ ⟨⟨⟨g,hg⟩,hrec⟩,rfl⟩
  have hz := Stab.kernel_diag_zero X R hx hg (LinearMap.mem_ker.mp hrec)
  have hout : g.2.2 = 0 := by
    apply TensorProduct.ext'
    intro v c
    let p := g.2.2.comp (TensorProduct.mk ℂ V C v)
    have hp : p = 0 := output_ext R hr.2.2
      (fun a b => Stab.kernel_output_zero X R hspan hg hz v a b)
    exact LinearMap.congr_fun hp c
  let d (i : I) : Changes A B C := (diagAt i g.1, diagAt i g.2.1, 0)
  have hd (i : I) : d i ∈ LinearMap.ker (tangent R) := by
    rw [LinearMap.mem_ker]
    ext a b
    change Stab.diag R i g a b + 0 = 0
    simp [hz]
  let f (i : I) : LinearMap.ker (thirdProjection R) :=
    ⟨⟨d i, hd i⟩, LinearMap.mem_ker.mpr rfl⟩
  refine ⟨f, Prod.ext ?_ (Prod.ext ?_ hout.symm)⟩
  · exact by_diagonal g.1 (fun i j hij a => hr.1 _ (fun b =>
      (Stab.off_diagonal X R hx hg i j hij a b).1))
  · exact by_diagonal g.2.1 (fun i j hij b => hr.2.1 _ (fun a =>
      (Stab.off_diagonal X R hx hg j i hij.symm a b).2))

omit [DecidableEq I] in
/-- The concise stabilizer dimension has one kernel contribution per point and one
projection-image contribution per connected component. -/
theorem concise_dimension [FiniteDimensional ℂ A] [FiniteDimensional ℂ B]
    [FiniteDimensional ℂ C] [FiniteDimensional ℂ V] (hx : Simple X)
    (hspan : Submodule.span ℂ (Set.range X) = ⊤) (hr : Concise R) :
    finrank ℂ (LinearMap.ker (tangent (mixed X R))) =
    Fintype.card I * finrank ℂ (LinearMap.ker (thirdProjection R)) +
    finrank ℂ (lineAlgebra X) * finrank ℂ (LinearMap.range (thirdProjection R)) := by
  classical
  rw [Stab.dimension X R hx, residual_eq_diagonal X R hx hspan hr,
    LinearMap.finrank_range_of_inj (putDiagonal_injective R),
    Stab.function_dimension I (LinearMap.ker (thirdProjection R)),
    (effectEquiv R hr.2.2).finrank_eq, add_comm]

end ATG.Cancellation
