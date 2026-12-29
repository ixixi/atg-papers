module

public import ATG.Cancellation.GhzPresentation

/-! Realizing matched lengths by a permutation of all the labels. -/

@[expose] public section
noncomputable section
namespace ATG.Cancellation.GHZ

open Module Submodule

variable {I J K V : Type} [AddCommGroup V] [Module ℂ V]

variable [Fintype I]

def route (b : I → J × Fin 3) (p : J → Fin 3) (i : I) : J × Bool :=
  ((b i).1,decide ((b i).2 = p (b i).1))

theorem count_block {U : Type} [Fintype U] (b : I → J × U) (j : J) :
    count (fun i => (b i).1) j = ∑ a, count b (j,a) := by
  classical
  simp only [count, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [Finset.card_eq_sum_card_fiberwise (f := fun i => (b i).2)
    (t := Finset.univ) (by intro i _; simp)]
  apply Finset.sum_congr rfl
  intro a _
  congr 1
  ext i
  simp [Prod.ext_iff]

theorem count_route (b : I → J × Fin 3) (p : J → Fin 3) (j : J) (k : Bool) :
    count (route b p) (j,k) = if k then count b (j,p j)
      else (∑ a, count b (j,a)) - count b (j,p j) := by
  classical
  have he : count (route b p) (j,true) = count b (j,p j) := by
    simp only [count, Nat.card_eq_fintype_card,Fintype.card_subtype]
    congr 1
    ext i
    by_cases e : (b i).1 = j <;> simp [route,Prod.ext_iff,e]
  cases k
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [← count_block b j, show count (fun i => (b i).1) j =
      count (fun i => (route b p i).1) j from rfl, count_block (route b p)]
    simp [he]
  · exact he

theorem route_iff (b : I → J × Fin 3) (t : I → K) :
    Packing (fun j a => count b (j,a)) (count t) ↔
      ∃ (p : J → Fin 3) (e : J × Bool ≃ K) (σ : Equiv.Perm I),
        ∀ i, t (σ i) = e (route b p i) := by
  classical
  constructor
  · rintro ⟨p,e,h⟩
    let f := e ∘ route b p
    have hc (k : K) : count f k = count t k := by
      obtain ⟨⟨j,a⟩,rfl⟩ := e.surjective k
      rw [h,←count_route b p j a]
      simp [count,f]
    let u (k : K) := Fintype.equivOfCardEq (α := {i // f i = k}) (β := {i // t i = k})
      (by simpa [count,Nat.card_eq_fintype_card] using hc k)
    exact ⟨p,e,Equiv.ofFiberEquiv u,Equiv.ofFiberEquiv_map u⟩
  · rintro ⟨p,e,σ,h⟩
    refine ⟨p,e,fun j a => ?_⟩
    rw [←count_route b p j a]
    exact Nat.card_congr (σ.subtypeEquiv (p := fun i => route b p i = (j,a))
      (q := fun i => t i = e (j,a)) (fun i => by simp [h])).symm

end ATG.Cancellation.GHZ
