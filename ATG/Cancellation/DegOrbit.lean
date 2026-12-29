module

public import ATG.Cancellation.DegFiber
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.Topology.Maps.Proper.Basic

/-! For a polynomial action of a finite-dimensional algebra, an orbit cannot
degenerate to another orbit with the same infinitesimal rank. -/

@[expose] public section
noncomputable section
namespace ATG.Cancellation.Slice

open Module MvPolynomial Set Filter NormedSpace
open scoped Topology

variable {G T : Type} [NormedRing G] [NormedAlgebra ℂ G] [FiniteDimensional ℂ G]
    [NormedAddCommGroup T] [NormedSpace ℂ T] [FiniteDimensional ℂ T]

theorem dense_units : Dense {g : G | IsUnit g} := by
  intro g
  have hs : (spectrum ℂ g).Finite := by
    apply (Module.End.finite_spectrum (Algebra.lmul ℂ G g)).subset
    intro z hz
    rw [spectrum.mem_iff, ← AlgHom.commutes (Algebra.lmul ℂ G) z, ← map_sub,
      Algebra.lmul_isUnit_iff]
    exact spectrum.mem_iff.mp hz
  have hc : Continuous (fun z : ℂ => g - algebraMap ℂ G z) := by
    simp_rw [Algebra.algebraMap_eq_smul_one]
    fun_prop
  apply mem_closure_iff_frequently.mpr
  intro hn
  have h0 : ∀ᶠ z : ℂ in 𝓝 0, ¬ IsUnit (g - algebraMap ℂ G z) := by
    have hh : ∀ᶠ z in 𝓝 (g - algebraMap ℂ G 0), ¬ IsUnit z := by simpa using hn
    exact (hc.continuousAt (x := 0)).eventually hh
  apply infinite_of_mem_nhds (0 : ℂ) h0
  exact hs.subset fun z hz => spectrum.mem_iff.mpr (mt IsUnit.sub_iff.mp hz)

theorem chart_open (E K : Submodule ℂ G) (he : IsCompl E K) :
    Set.range (fun z : E × K => (1 + z.1.val) * exp z.2.val) ∈ 𝓝 (1 : G) := by
  have : CompleteSpace G := FiniteDimensional.completeSpace ℂ G
  have : CompleteSpace (E × K) := FiniteDimensional.completeSpace ℂ (E × K)
  let a := E.subtypeL.comp (ContinuousLinearMap.fst ℂ E K)
  let b := K.subtypeL.comp (ContinuousLinearMap.snd ℂ E K)
  have h₁ : HasStrictFDerivAt (fun z => 1 + a z) a 0 := a.hasStrictFDerivAt.const_add 1
  have h₂ : HasStrictFDerivAt exp (1 : G →L[ℂ] G) (b 0) := by
    rw [map_zero]; exact hasStrictFDerivAt_exp_zero
  have h₃ := h₁.mul' (h₂.comp 0 b.hasStrictFDerivAt)
  have hd : HasStrictFDerivAt (fun z : E × K => (1 + z.1.val) * exp z.2.val) (a + b) 0 := by
    convert! h₃ using 1
    apply ContinuousLinearMap.ext
    intro z
    simp [add_comm]
  have hsurj : (a + b).range = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro z
    exact ⟨(E.projectionOnto K he z,K.projectionOnto E he.symm z),
      Submodule.projection_add_projection_eq_self he z⟩
  have hm := hd.map_nhds_eq_of_surj hsurj
  have hr := Filter.range_mem_map (f := 𝓝 (0 : E × K))
    (m := fun z : E × K => (1 + z.1.val) * exp z.2.val)
  rw [hm] at hr
  simpa using hr

/-- A polynomial linear action, with its differential at the identity. -/
structure Action (G T : Type) [NormedRing G] [NormedAlgebra ℂ G]
    [NormedAddCommGroup T] [NormedSpace ℂ T] where
  act : G → T →L[ℂ] T
  d : T → G →L[ℂ] T
  one : ∀ x, act 1 x = x
  mul : ∀ g h x, act (g*h) x = act g (act h x)
  cont : Continuous (fun p : G × T => act p.1 p.2)
  deriv : ∀ x, HasStrictFDerivAt (fun p : G × T => act p.1 p.2)
    ((d x).coprod (ContinuousLinearMap.id ℂ T)) (1,x)
  poly : ∀ {ι : Type} [Fintype ι] (l : (ι → ℂ) →ₗ[ℂ] G) (x : T),
    Poly (fun t => act (1 + l t) x)

namespace Action

variable (F : Action G T)

def orbit (x : T) : Set T := {z | ∃ g, IsUnit g ∧ F.act g x = z}

omit [FiniteDimensional ℂ T] in
theorem closure_le (x : T) :
    closure (Set.range (fun g => F.act g x)) ⊆ closure (F.orbit x) := by
  apply closure_minimal _ isClosed_closure
  rintro _ ⟨g,rfl⟩
  have hc : Continuous (fun g => F.act g x) :=
    F.cont.comp (continuous_id.prodMk continuous_const)
  exact (closure_mono (show (fun h => F.act h x) '' {h | IsUnit h} ⊆ F.orbit x from
    fun _ ⟨h,hh,he⟩ => ⟨h,hh,he⟩)) (mem_closure_image hc.continuousAt (dense_units g))

omit [FiniteDimensional ℂ T] in
theorem exp_fixes (x : T) (k : G) (hk : F.d x k = 0) : F.act (exp k) x = x := by
  have : CompleteSpace G := FiniteDimensional.completeSpace ℂ G
  let +nondep : NormedAlgebra ℚ G := .restrictScalars ℚ ℂ G
  let f := fun t : ℂ => F.act (exp (t • k)) x
  have h0 : HasDerivAt f 0 0 := by
    have hd : HasFDerivAt (fun g => F.act g x) (F.d x) 1 := by
      convert! (F.deriv x).hasFDerivAt.comp 1 (hasFDerivAt_prodMk_left (1 : G) x) using 1
      ext u
      simp
    have h : HasDerivAt (fun t : ℂ => exp (t • k)) k 0 := by
      simpa using hasDerivAt_exp_smul_const k (0 : ℂ)
    simpa [hk, f, Function.comp_def] using
      hd.comp_hasDerivAt_of_eq 0 h (by simp)
  have h (t : ℂ) : HasDerivAt f 0 t := by
    have h' : HasDerivAt (fun u => f (u - t)) 0 t :=
      HasDerivAt.comp_sub_const t t (by simpa using h0)
    have e : (fun u => F.act (exp (t • k)) (f (u-t))) = f := by
      funext u
      have comm := ((Commute.refl k).smul_left t).smul_right (u-t)
      simp only [f, ← F.mul, ← exp_add_of_commute comm, ← add_smul, show t + (u-t) = u by abel]
    have he := (F.act (exp (t • k))).hasFDerivAt.comp_hasDerivAt t h'
    simpa only [Function.comp_def, e, map_zero] using he
  have eq := is_const_of_deriv_eq_zero (fun t => (h t).differentiableAt)
    (fun t => (h t).deriv) 1 0
  simpa [f, F.one] using eq

omit [FiniteDimensional ℂ G] [FiniteDimensional ℂ T] in
theorem identity_extension (x : T) {ι : Type} [Fintype ι] (c : ι → T →ₗ[ℂ] ℂ)
    (p : MvPolynomial ι ℂ)
    (h : ∀ᶠ g in 𝓝 (1 : G), aeval (fun i => c i (F.act g x)) p = 0)
    (g : G) : aeval (fun i => c i (F.act g x)) p = 0 := by
  let l : (Unit → ℂ) →ₗ[ℂ] G := (LinearMap.proj ()).smulRight (g - 1)
  choose q hq using fun i => F.poly l x (c i)
  have ha : AnalyticOnNhd ℂ (fun t => aeval (fun i => c i (F.act (1 + l t) x)) p) univ := by
    refine AnalyticOnNhd.aeval_mvPolynomial ?_ p
    intro i
    simp_rw [← hq i]
    exact AnalyticOnNhd.eval_mvPolynomial (q i)
  have hc : Tendsto (fun t => 1 + l t) (𝓝 0) (𝓝 (1 : G)) := by
    simpa [Pi.add_def] using (continuous_const.add l.continuous_of_finiteDimensional :
      Continuous (fun t => 1 + l t)).tendsto 0
  have he := ha.eq_of_eventuallyEq analyticOnNhd_const (hc.eventually h)
  simpa [l] using congrFun he (1 : Unit → ℂ)

theorem generic_slice (x : T) {ι : Type} [Fintype ι] (π : T →ₗ[ℂ] ι → ℂ)
    (hr : finrank ℂ (F.d x).range = Fintype.card ι)
    {s : Set (ι → ℂ)} {v : ι → ℂ} (hs : s ∈ 𝓝 v) :
    ∃ w ∈ s, {z ∈ F.orbit x | π z = w}.Finite := by
  let K := (F.d x).ker
  obtain ⟨E,hE⟩ := K.exists_isCompl
  have he : finrank ℂ (ι → ℂ) = finrank ℂ E := by
    rw [Module.finrank_pi, ← hr]
    exact Nat.add_right_cancel <|
      (F.d x).toLinearMap.finrank_range_add_finrank_ker.trans
        (Submodule.finrank_add_eq_of_isCompl hE.symm).symm
  let e := LinearEquiv.ofFinrankEq _ _ he
  let l := E.subtype.comp e.toLinearMap
  refine finite_fiber _ _ (fun c => ?_) hs
  obtain ⟨p,hp,hq⟩ := relation (F.poly l x) π c
  refine ⟨p,hp,?_⟩
  rintro _ ⟨g,_,rfl⟩
  let ψ : Option ι → T →ₗ[ℂ] ℂ :=
    fun i => Option.elim i c (fun j => (LinearMap.proj j).comp π)
  have eψ (z : T) : (fun i => ψ i z) = (fun i => Option.elim i (c z) (π z)) := by
    funext i
    cases i <;> rfl
  rw [← eψ]
  apply F.identity_extension x ψ p _ g
  filter_upwards [chart_open E K hE.symm]
  rintro _ ⟨⟨u,k⟩,rfl⟩
  rw [F.mul, F.exp_fixes x _ k.property, eψ]
  simpa [l] using hq (e.symm u)

theorem slice_open (y : T) {ι : Type} [Fintype ι] (π : T →ₗ[ℂ] ι → ℂ)
    (hs : Function.Surjective (fun g => π (F.d y g)))
    {K : Set G} (hK : K ∈ 𝓝 (1 : G)) :
    (fun p : G × T => (π (F.act p.1 p.2),p.2)) '' (K ×ˢ univ) ∈ 𝓝 (π y,y) := by
  have : CompleteSpace (G × T) := FiniteDimensional.completeSpace ℂ (G × T)
  have : CompleteSpace ((ι → ℂ) × T) := FiniteDimensional.completeSpace ℂ ((ι → ℂ) × T)
  let f := fun p : G × T => (π (F.act p.1 p.2),p.2)
  let L := π.toContinuousLinearMap
  let D := (F.d y).coprod (ContinuousLinearMap.id ℂ T)
  let d := (L.comp D).prod (ContinuousLinearMap.snd ℂ G T)
  have hd : HasStrictFDerivAt f d (1,y) :=
    (L.hasStrictFDerivAt.comp (1,y) (F.deriv y)).prodMk hasStrictFDerivAt_snd
  have hsurj : d.range = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    rintro ⟨v,z⟩
    obtain ⟨g,hg⟩ := hs (v - π z)
    refine ⟨(g,z), Prod.ext ?_ rfl⟩
    change π (F.d y g + z) = v
    dsimp only at hg
    rw [map_add, hg, sub_add_cancel]
  have hm := hd.map_nhds_eq_of_surj hsurj
  have h' : f '' (K ×ˢ univ) ∈ Filter.map f (𝓝 (1,y)) :=
    Filter.image_mem_map (mem_nhds_prod_iff.mpr ⟨K,hK,univ,univ_mem,Subset.rfl⟩)
  rw [hm] at h'
  simpa [f, F.one] using h'

omit [FiniteDimensional ℂ G] [FiniteDimensional ℂ T] in
theorem slice_closed (S : Set T) (hs : S.Finite) (K : Set G) (hK : IsCompact K) :
    IsClosed {z | ∃ g ∈ K, F.act g z ∈ S} := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let f := fun p : K × T => F.act p.1.val p.2
  have hc : Continuous f :=
    F.cont.comp ((continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd)
  have he : {z | ∃ g ∈ K, F.act g z ∈ S} = Prod.snd '' (f ⁻¹' S) := by
    ext z
    constructor
    · rintro ⟨g,hg,h⟩
      exact ⟨(⟨g,hg⟩,z),h,rfl⟩
    · rintro ⟨⟨⟨g,hg⟩,w⟩,h,rfl⟩
      exact ⟨g,hg,h⟩
  rw [he]
  exact isClosedMap_snd_of_compactSpace _ (hs.isClosed.preimage hc)

/-- In the ordinary complex topology, degeneration at equal differential rank
is already equivalence under the units. -/
theorem same_orbit {x y : T} (h : y ∈ closure (Set.range (fun g => F.act g x)))
    (hr : finrank ℂ (F.d x).range = finrank ℂ (F.d y).range) :
    ∃ g, IsUnit g ∧ F.act g x = y := by
  classical
  have : ProperSpace G := FiniteDimensional.proper ℂ G
  let D := (F.d y).range
  let e := (Module.finBasis ℂ D).equivFun
  let π := e.toLinearMap.comp D.subtype.leftInverse
  have hs : Function.Surjective (fun g => π (F.d y g)) := by
    intro v
    obtain ⟨w,hw⟩ := e.surjective v
    obtain ⟨g,hg⟩ := w.property
    refine ⟨g,?_⟩
    change F.d y g = (w : T) at hg
    change e (D.subtype.leftInverse (F.d y g)) = v
    rw [hg]
    exact (congrArg e (LinearMap.leftInverse_apply_of_inj D.ker_subtype w)).trans hw
  obtain ⟨K,hK,hU,hc⟩ := local_compact_nhds (Units.nhds (1 : Gˣ))
  obtain ⟨s,hs',t,ht,hst⟩ := mem_nhds_prod_iff.mp (F.slice_open y π hs hK)
  obtain ⟨v,hv,hf⟩ := F.generic_slice x π (by rw [Fintype.card_fin]; exact hr) hs'
  let S := {w ∈ F.orbit x | π w = v}
  have hy : y ∈ {z | ∃ g ∈ K, F.act g z ∈ S} := by
    apply (F.slice_closed S hf K hc).closure_subset
    apply mem_closure_iff_frequently.mpr
    have horb := mem_closure_iff_frequently.mp (F.closure_le x h)
    apply (horb.and_eventually (eventually_mem_set.mpr ht)).mono
    rintro z ⟨⟨a,ha,he⟩,hz⟩
    obtain ⟨⟨g,w⟩,hg,hgw⟩ := hst (show (v,z) ∈ s ×ˢ t from ⟨hv,hz⟩)
    have heq : w = z := congrArg Prod.snd hgw
    subst w
    refine ⟨g,hg.1,⟨⟨g*a,(show IsUnit g from hU hg.1).mul ha,?_⟩,congrArg Prod.fst hgw⟩⟩
    rw [F.mul, he]
  obtain ⟨g,hg,⟨a,ha,he⟩,_⟩ := hy
  obtain ⟨u,rfl⟩ := (show IsUnit g from hU hg)
  refine ⟨↑u⁻¹ * a, (u⁻¹).isUnit.mul ha, ?_⟩
  rw [F.mul, he, ← F.mul, Units.inv_mul, F.one]

end Action
end ATG.Cancellation.Slice
