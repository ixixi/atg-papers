module

public import ATG.Cancellation.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Projection

/-! Components of a column configuration via its diagonal endomorphisms. -/

@[expose] public section
noncomputable section
namespace ATG.Cancellation

open Module Submodule
variable {I V : Type} [AddCommGroup V] [Module ℂ V]

/-- The possible lists of eigenvalues on the marked lines. -/
def lineAlgebra (X : I → V) : Submodule ℂ (I → ℂ) where
  carrier := {c | ∃ f : V →ₗ[ℂ] V, ∀ i, f (X i) = c i • X i}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro a b ⟨f,hf⟩ ⟨g,hg⟩
    exact ⟨f+g, fun i => by simp [hf, hg, add_smul]⟩
  smul_mem' := by
    rintro c a ⟨f,hf⟩
    exact ⟨c • f, fun i => by simp [hf, smul_smul]⟩

theorem lineAlgebra_one (X : I → V) : (1 : I → ℂ) ∈ lineAlgebra X :=
  ⟨LinearMap.id, by simp⟩

theorem lineAlgebra_mul {X : I → V} {a b : I → ℂ}
    (ha : a ∈ lineAlgebra X) (hb : b ∈ lineAlgebra X) : a * b ∈ lineAlgebra X := by
  obtain ⟨f,hf⟩ := ha
  obtain ⟨g,hg⟩ := hb
  exact ⟨g.comp f, fun i => by simp [hf, hg, smul_smul]⟩

/-- Two columns are equivalent if no diagonal endomorphism separates them. -/
def columnRelation (X : I → V) : Setoid I where
  r i j := ∀ a ∈ lineAlgebra X, a i = a j
  iseqv := ⟨fun _ _ _ => rfl, fun h a ha => (h a ha).symm,
    fun h k a ha => (h a ha).trans (k a ha)⟩

abbrev ColumnClass (X : I → V) := Quotient (columnRelation X)

def columnClass (X : I → V) (i : I) : ColumnClass X := Quotient.mk _ i

theorem columnClass_out (X : I → V) (q : ColumnClass X) :
    columnClass X q.out = q := Quotient.out_eq q

theorem columnClass_eq {X : I → V} {i j : I} :
    columnClass X i = columnClass X j ↔ ∀ a ∈ lineAlgebra X, a i = a j :=
  ⟨Quotient.exact, fun h => @Quotient.sound I (columnRelation X) i j h⟩

theorem lineAlgebra_indicator [Fintype I] (X : I → V)
    [DecidableEq (ColumnClass X)] (q : ColumnClass X) :
    (fun i => if columnClass X i = q then (1 : ℂ) else 0) ∈ lineAlgebra X := by
  classical
  have sep (j : I) : ∃ f ∈ lineAlgebra X, f q.out = 1 ∧ (columnClass X j ≠ q → f j = 0) := by
    by_cases hj : columnClass X j = q
    · exact ⟨1, lineAlgebra_one X, rfl, fun hn => (hn hj).elim⟩
    have hn : ¬ (∀ a ∈ lineAlgebra X, a q.out = a j) := by
      intro h
      exact hj ((columnClass_eq.mpr h).symm.trans (columnClass_out X q))
    push Not at hn
    obtain ⟨a,ha,hij⟩ := hn
    refine ⟨(a q.out - a j)⁻¹ • (a - a j • (1 : I → ℂ)),
      (lineAlgebra X).smul_mem _ ((lineAlgebra X).sub_mem ha
        ((lineAlgebra X).smul_mem _ (lineAlgebra_one X))), ?_, ?_⟩
    · simp [sub_ne_zero.mpr hij]
    · simp
  choose f hf h1 h0 using sep
  have hm (s : Finset I) : ∏ i ∈ s, f i ∈ lineAlgebra X := by
    induction s using Finset.induction_on with
    | empty => simpa using lineAlgebra_one X
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi]
      exact lineAlgebra_mul (hf i) ih
  convert hm Finset.univ using 1
  funext i
  rw [Finset.prod_apply]
  by_cases hi : columnClass X i = q
  · rw [ite_eq_left hi]
    symm
    exact Finset.prod_eq_one fun j _ =>
      (columnClass_eq.mp (hi.trans (columnClass_out X q).symm) _ (hf j)).trans (h1 j)
  · rw [ite_eq_right hi]
    exact (Finset.prod_eq_zero (f := fun j => f j i) (Finset.mem_univ i) (h0 i hi)).symm

theorem lineAlgebra_finrank [Fintype I] (X : I → V) [Fintype (ColumnClass X)] :
    finrank ℂ (lineAlgebra X) = Fintype.card (ColumnClass X) := by
  classical
  let ev : lineAlgebra X →ₗ[ℂ] (ColumnClass X → ℂ) :=
    { toFun := fun a q => a.val q.out
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have inj : Function.Injective ev := by
    intro a b hab
    ext i
    have h := columnClass_eq.mp (columnClass_out X (columnClass X i))
    exact (h _ a.property).symm.trans ((congrFun hab (columnClass X i)).trans (h _ b.property))
  have surj : Function.Surjective ev := by
    intro f
    refine ⟨⟨∑ q, f q • (fun i => if columnClass X i = q then (1 : ℂ) else 0),
      (lineAlgebra X).sum_mem fun q _ => (lineAlgebra X).smul_mem _ (lineAlgebra_indicator X q)⟩,
      ?_⟩
    funext q
    simp [ev, Finset.sum_apply, columnClass_out]
  exact (LinearEquiv.ofBijective ev ⟨inj, surj⟩).finrank_eq.trans (Module.finrank_pi ℂ)

/-- A column separation is a partition whose two spans are disjoint. -/
def columnSpan (X : I → V) (s : Set I) : Submodule ℂ V := span ℂ (X '' s)

theorem indicator_iff_disjoint (X : I → V) (s : Set I) [DecidablePred (· ∈ s)] :
    (fun i => if i ∈ s then (1 : ℂ) else 0) ∈ lineAlgebra X ↔
      Disjoint (columnSpan X s) (columnSpan X sᶜ) := by
  constructor
  · rintro ⟨f,hf⟩
    have hl : columnSpan X s ≤ LinearMap.ker (f - LinearMap.id) := by
      apply span_le.mpr
      rintro _ ⟨i,hi,rfl⟩
      simp [LinearMap.mem_ker, hf, hi]
    have hr : columnSpan X sᶜ ≤ LinearMap.ker f := by
      apply span_le.mpr
      rintro _ ⟨i,hi,rfl⟩
      simp [LinearMap.mem_ker, hf, show i ∉ s from hi]
    exact disjoint_def.mpr fun v hv hw => by
      have h := LinearMap.mem_ker.mp (hl hv)
      simpa [LinearMap.mem_ker.mp (hr hw)] using h
  · intro hd
    obtain ⟨p,hp⟩ := (columnSpan X s ⊔ columnSpan X sᶜ).exists_isCompl
    have hc : IsCompl (columnSpan X s) (columnSpan X sᶜ ⊔ p) := by
      exact hd.isCompl_sup_right_of_isCompl_sup_left hp
    refine ⟨Submodule.projection _ _ hc, fun i => ?_⟩
    by_cases hi : i ∈ s
    · simp only [ite_eq_left hi, one_smul]
      exact Submodule.projection_apply_of_mem_left hc (subset_span ⟨i,hi,rfl⟩)
    · simp only [ite_eq_right hi, zero_smul]
      exact Submodule.projection_apply_of_mem_right hc
        (Submodule.mem_sup_left (subset_span (Set.mem_image_of_mem X (show i ∈ sᶜ from hi))))

theorem columnClass_eq_iff_no_separation [Fintype I] (X : I → V) (i j : I) :
    columnClass X i = columnClass X j ↔
      ∀ s : Set I, Disjoint (columnSpan X s) (columnSpan X sᶜ) → i ∈ s → j ∈ s := by
  classical
  constructor
  · intro h s hs hi
    have he := columnClass_eq.mp h _ ((indicator_iff_disjoint X s).mpr hs)
    by_contra hj
    simp [hi, hj] at he
  · intro h
    exact (h {k | columnClass X k = columnClass X i}
      ((indicator_iff_disjoint X _).mp (lineAlgebra_indicator X _)) rfl).symm

end ATG.Cancellation
