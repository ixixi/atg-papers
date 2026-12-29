module

public import ATG.Cancellation.GhzTypes
public import ATG.Cancellation.DegComponents
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FinCases

/-! Presenting configurations by their exact spaces of linear relations. -/

@[expose] public section
noncomputable section
namespace ATG.Cancellation.GHZ

open Module Submodule

variable {I J K V : Type} [AddCommGroup V] [Module ℂ V]

/-- Label multiplicity in a fiber. -/
def count (b : I → J) (j : J) : ℕ := Nat.card {i // b i = j}

theorem count_surj {b : I → J} (h : ∀ j, 0 < count b j) : Function.Surjective b := by
  intro j
  obtain ⟨⟨i,hi⟩⟩ := Nat.card_pos_iff.mp (h j) |>.1
  exact ⟨i,hi⟩

theorem partition_exists [Fintype I] [Fintype J] (l : J → ℕ)
    (h : Fintype.card I = ∑ j, l j) : ∃ b : I → J, ∀ j, count b j = l j := by
  classical
  let e := Fintype.equivOfCardEq (α := I) (β := Σ j, Fin (l j)) (by simpa using h)
  refine ⟨fun i => (e i).1, fun j => ?_⟩
  let f : {i // (e i).1 = j} ≃ Fin (l j) :=
    (e.subtypeEquiv (p := fun i => (e i).1 = j) (q := fun i => i.1 = j)
      (fun _ => Iff.rfl)).trans {
      toFun := fun v => v.property ▸ v.val.2
      invFun := fun a => ⟨⟨j,a⟩,rfl⟩
      left_inv := by rintro ⟨⟨k,a⟩,rfl⟩; rfl
      right_inv := by intro a; rfl }
  exact (Nat.card_congr f).trans (Nat.card_fin _)

/-- Pull scalar parameters back to labels. -/
def pull (b : I → J) : (J → ℂ) →ₗ[ℂ] I → ℂ :=
  LinearMap.pi fun i => LinearMap.proj (b i)

theorem pull_injective {b : I → J} (h : Function.Surjective b) :
    Function.Injective (pull b) := by
  intro c d e
  funext j
  obtain ⟨i,rfl⟩ := h j
  exact congrFun e i

/-- All relations in a block are constant on its three parts and sum to zero
when each part is counted just once. -/
def blockMap (b : I → J × Fin 3) : (J × Bool → ℂ) →ₗ[ℂ] I → ℂ :=
  LinearMap.pi fun i =>
    let u := LinearMap.proj (R := ℂ) (φ := fun _ : J × Bool => ℂ) ((b i).1,true)
    let v := LinearMap.proj (R := ℂ) (φ := fun _ : J × Bool => ℂ) ((b i).1,false)
    if (b i).2 = 0 then u else if (b i).2 = 1 then v else -(u + v)

theorem blockMap_apply (b : I → J × Fin 3) (c : J × Bool → ℂ) (i : I) :
    blockMap b c i = if (b i).2 = 0 then c ((b i).1,true)
      else if (b i).2 = 1 then c ((b i).1,false)
      else -(c ((b i).1,true) + c ((b i).1,false)) := by
  simp only [blockMap, LinearMap.pi_apply]
  split_ifs <;> rfl

theorem blockMap_injective {b : I → J × Fin 3} (h : Function.Surjective b) :
    Function.Injective (blockMap b) := by
  intro c d e
  funext ⟨j,k⟩
  obtain ⟨i,hi⟩ := h (j,if k then 0 else 1)
  have he := congrFun e i
  cases k <;> simpa [blockMap_apply, hi] using he

theorem blockMap_range (b : I → J × Fin 3) (c : I → ℂ) :
    c ∈ (blockMap b).range ↔ ∃ d : J → Fin 3 → ℂ, (∀ j, ∑ a, d j a = 0) ∧
      ∀ i, c i = d (b i).1 (b i).2 := by
  constructor
  · rintro ⟨u,rfl⟩
    refine ⟨fun j a => if a = 0 then u (j,true) else if a = 1 then u (j,false)
      else -(u (j,true) + u (j,false)), ?_, blockMap_apply b u⟩
    intro j
    simp [Fin.sum_univ_three]
  · rintro ⟨d,h,e⟩
    refine ⟨fun t => if t.2 then d t.1 0 else d t.1 1, ?_⟩
    funext i
    rw [blockMap_apply,e]
    have hd := h (b i).1
    rw [Fin.sum_univ_three] at hd
    generalize (b i).2 = a
    fin_cases a <;> simp
    simpa using neg_eq_of_add_eq_zero_right hd

variable [Fintype I]

/-- Synthesis of columns from coefficients. -/
def combine (X : I → V) : (I → ℂ) →ₗ[ℂ] V where
  toFun c := ∑ i, c i • X i
  map_add' c d := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' t c := by simp [Finset.smul_sum, mul_smul]

theorem combine_single [DecidableEq I] (X : I → V) (i : I) :
    combine X (Pi.single i 1) = X i := by
  simp [combine, Pi.single_apply, ite_smul]

theorem combine_span {X : I → V} :
    span ℂ (Set.range X) = ⊤ ↔ Function.Surjective (combine X) := by
  rw [Submodule.eq_top_iff']
  simp only [Submodule.mem_span_range_iff_exists_fun ℂ, Function.Surjective]
  rfl

theorem realize [Fintype J] [FiniteDimensional ℂ V]
    (u : (J → ℂ) →ₗ[ℂ] I → ℂ) (hu : Function.Injective u)
    (hd : finrank ℂ V + Fintype.card J = Fintype.card I) :
    ∃ X : I → V, span ℂ (Set.range X) = ⊤ ∧ (combine X).ker = u.range := by
  classical
  let e := LinearEquiv.ofFinrankEq ((I → ℂ) ⧸ u.range) V (R := ℂ) (by
    have h := finrank_quotient_add_finrank u.range
    rw [LinearMap.finrank_range_of_inj hu, finrank_pi, finrank_pi] at h
    omega)
  let g := e.toLinearMap.comp u.range.mkQ
  let X := fun i => g (Pi.single i 1)
  have he : combine X = g := by
    apply LinearMap.ext
    intro c
    change ∑ i, c i • g (Pi.single i 1) = g c
    simp_rw [← map_smul]
    rw [← map_sum]
    congr 1
    funext i
    simp [Finset.sum_apply, Pi.single_apply, mul_ite]
  refine ⟨X, combine_span.mpr ?_, ?_⟩
  · rw [he]
    exact e.surjective.comp u.range.mkQ_surjective
  · rw [he]
    ext c
    simp [g]

theorem descend {X : I → V} (hs : span ℂ (Set.range X) = ⊤)
    (g : (I → ℂ) →ₗ[ℂ] V) (hg : ∀ c, combine X c = 0 → g c = 0) :
    ∃ f : Module.End ℂ V, ∀ c, f (combine X c) = g c := by
  obtain ⟨s,he⟩ := (combine X).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (combine_span.mp hs))
  refine ⟨g.comp s, fun c => ?_⟩
  exact sub_eq_zero.mp (by
    rw [LinearMap.comp_apply, ← map_sub]
    apply hg
    rw [map_sub, ← LinearMap.comp_apply, he]
    simp)

end ATG.Cancellation.GHZ
