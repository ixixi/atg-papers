module

public import ATG.Cancellation.GhzDivisor

/-! Common dimensions, complements and the representative column in the split. -/

@[expose] public section
noncomputable section
namespace ATG.Cancellation.GHZ

open Module Submodule

variable {I J K V : Type} [AddCommGroup V] [Module ℂ V]

/-- A single ambient space for the two presentations, with no choices of
standard block sizes imposed. The circuit count is twice the block count. -/
theorem present_lists [Fintype I] [Fintype J] [Fintype K]
    {b : I → J × Fin 3} {t : I → K}
    (hb : Function.Surjective b) (ht : Function.Surjective t)
    (hs : ∀ j a d, a ≠ d → 3 ≤ count b (j,a) + count b (j,d))
    (hl : ∀ k, 3 ≤ count t k)
    (hc : Fintype.card K = 2 * Fintype.card J) :
    ∃ X Y : I → Fin (Fintype.card I - 2 * Fintype.card J) → ℂ,
      Blocks X b ∧ Circuits Y t ∧ Simple X ∧ Simple Y ∧
      span ℂ (Set.range X) = ⊤ ∧ span ℂ (Set.range Y) = ⊤ ∧
      finrank ℂ (lineAlgebra X) = Fintype.card J ∧
      finrank ℂ (lineAlgebra Y) = 2 * Fintype.card J := by
  let W := Fin (Fintype.card I - 2 * Fintype.card J) → ℂ
  have hd : finrank ℂ W + Fintype.card K = Fintype.card I := by
    have hle := Fintype.card_le_of_surjective t ht
    unfold W
    rw [finrank_pi,Fintype.card_fin]
    omega
  have hd' : finrank ℂ W + Fintype.card (J × Bool) = Fintype.card I := by
    rw [Fintype.card_prod,Fintype.card_bool]
    omega
  obtain ⟨X,hx,hxb⟩ := realize (blockMap b) (blockMap_injective hb) hd'
  obtain ⟨Y,hy,hyt⟩ := realize (pull t) (pull_injective ht) hd
  have xp : Blocks X b := by
    intro c
    rw [← LinearMap.mem_ker,hxb,blockMap_range]
  have yp : Circuits Y t := by
    intro c
    rw [← LinearMap.mem_ker,hyt]
    exact ⟨fun ⟨d,h⟩ => ⟨d,fun i => congrFun h.symm i⟩,
      fun ⟨d,h⟩ => ⟨d,(funext h).symm⟩⟩
  exact ⟨X,Y,xp,yp,xp.simple hs,yp.simple hl,hx,hy,xp.components hb hx,
    (yp.components ht hy).trans hc⟩

/-- The designated target parts are precisely the minimal dependent sets.
The forward implication is the dependence test used in the split argument. -/
theorem Circuits.dependent_iff_contains [Fintype I] {Y : I → V} {t : I → K}
    (h : Circuits Y t) (ht : Function.Surjective t) (s : Set I) :
    (¬LinearIndependent ℂ (fun i : s => Y i)) ↔ ∃ k, ∀ i, t i = k → i ∈ s := by
  classical
  refine ⟨fun hs => h.contains (Equiv.refl I) s hs, ?_⟩
  rintro ⟨k,hk⟩
  obtain ⟨a,ha⟩ := ht k
  apply (dependent_iff Y s).mpr
  refine ⟨fun i => if t i = k then 1 else 0,
    (h _).mpr ⟨fun j => if j = k then 1 else 0,fun _ => rfl⟩,⟨a,by simp [ha]⟩,?_⟩
  exact fun i hi => hk i (by by_contra he; simp [he] at hi)

theorem Circuits.minimal_iff [Fintype I] {Y : I → V} {t : I → K}
    (h : Circuits Y t) (ht : Function.Surjective t) (s : Set I) :
    ((¬LinearIndependent ℂ (fun i : s => Y i)) ∧
      ∀ w : Set I, w ⊆ s → (¬LinearIndependent ℂ (fun i : w => Y i)) → s ⊆ w) ↔
      ∃ k, s = {i | t i = k} := by
  constructor
  · rintro ⟨hd,hm⟩
    obtain ⟨k,hk⟩ := (h.dependent_iff_contains ht s).mp hd
    have sub : {i | t i = k} ⊆ s := fun i hi => hk i hi
    exact ⟨k,Set.Subset.antisymm (hm _ sub ((h.dependent_iff_contains ht _).mpr
      ⟨k,fun _ hi => hi⟩)) sub⟩
  · rintro ⟨k,rfl⟩
    refine ⟨(h.dependent_iff_contains ht _).mpr ⟨k,fun _ hi => hi⟩, ?_⟩
    intro w hw hd
    obtain ⟨j,hj⟩ := (h.dependent_iff_contains ht w).mp hd
    obtain ⟨a,ha⟩ := ht j
    have he : t a = k := hw (hj a ha)
    have heq : j = k := ha.symm.trans he
    rw [heq] at hj
    exact fun i hi => hj i hi

/-- A single test relation of type (1,0,-1) or (0,1,-1) forces the
multiplier to be constant across the two parts in its support. -/
theorem Blocks.test_multiplier [Fintype I] {X : I → V} {b : I → J × Fin 3}
    (h : Blocks X b) (hb : Function.Surjective b)
    (w : I → ℂ) (a : Fin 3) (ha : a ≠ 2)
    (hw : combine X (fun i => w i *
      (if (b i).2 = a then 1 else if (b i).2 = 2 then -1 else 0)) = 0)
    (j : J) (i k : I) (hi : b i = (j,a)) (hk : b k = (j,2)) : w i = w k := by
  obtain ⟨d,hd,he⟩ := (h _).mp hw
  have hu : w i = d j a := by simpa [hi] using he i
  have hv : -w k = d j 2 := by simpa [hk,Ne.symm ha] using he k
  have hh := hd j
  rw [Fin.sum_univ_three] at hh
  fin_cases a
  · obtain ⟨l,hl⟩ := hb (j,1)
    have hz : d j 1 = 0 := by simpa [hl] using (he l).symm
    rw [hz,add_zero,← hv] at hh
    exact hu.trans (sub_eq_zero.mp (by simpa [sub_eq_add_neg] using hh))
  · obtain ⟨l,hl⟩ := hb (j,0)
    have hz : d j 0 = 0 := by simpa [hl] using (he l).symm
    rw [hz,zero_add,← hv] at hh
    exact hu.trans (sub_eq_zero.mp (by simpa [sub_eq_add_neg] using hh))
  · exact (ha rfl).elim

/-- Preservation of relations supplies both tests for any eigenvalue list. -/
theorem Blocks.eq_by_tests [Fintype I] {X : I → V} {b : I → J × Fin 3}
    (h : Blocks X b) (hb : Function.Surjective b) (hs : span ℂ (Set.range X) = ⊤)
    (w : I → ℂ) (hw : w ∈ lineAlgebra X) (a : Fin 3) (ha : a ≠ 2)
    (j : J) (i k : I) (hi : b i = (j,a)) (hk : b k = (j,2)) : w i = w k := by
  let v : Fin 3 → ℂ := fun d => if d = a then 1 else if d = 2 then -1 else 0
  have hv : ∑ d, v d = 0 := by
    fin_cases a <;> simp_all [v, Fin.sum_univ_three]
  have hc : combine X (fun l => v (b l).2) = 0 :=
    (h _).mpr ⟨fun _ => v,fun _ => hv,fun _ => rfl⟩
  exact h.test_multiplier hb w a ha ((multiplier_iff hs w).mp hw _ hc) j i k hi hk

/-- For each of the three omitted parts, identify the whole circuit
inside the complement. True selects the single part. -/
theorem contained_circuit (b : I → J × Fin 3) (p : J → Fin 3) (j : J)
    (a : Fin 3) (i : I) (hi : route b p i = (j,decide (a ≠ p j))) :
    (b i).1 = j ∧ (b i).2 ≠ a := by
  have h := congrArg Prod.fst hi
  change (b i).1 = j at h
  have e := congrArg Prod.snd hi
  change decide ((b i).2 = p (b i).1) = decide (a ≠ p j) at e
  rw [h] at e
  refine ⟨h,fun he => ?_⟩
  rw [he] at e
  by_cases ha : a = p j <;> simp [ha] at e

/-- Among the labels of the chosen part, only the representative contributes
to the adjustment, with coefficient one at every label of the next part. -/
theorem adjust_chosen [DecidableEq I] (b : I → J × Fin 3) (p : J → Fin 3)
    (r : J → I) (i : I) (hi : (b i).2 = p (b i).1) (k : I) :
    adjust b p r (Pi.single i 1) k =
      if (b k).2 = p (b k).1 + 1 ∧ r (b k).1 = i then 1 else 0 := by
  have hn (a : Fin 3) : a ≠ a + 1 := by fin_cases a <;> decide
  have hz (h : (b k).2 ≠ p (b k).1) : k ≠ i := fun e => h (e.symm ▸ hi)
  by_cases h : (b k).2 = p (b k).1
  · simp [adjust,h,hn]
  · by_cases h' : (b k).2 = p (b k).1 + 1
    · simp [adjust,h',hz h,Pi.single_apply]
    · simp [adjust,h,h',hz h]

theorem representative_offset [Fintype I] [DecidableEq J] {b : I → J × Fin 3} (p : J → Fin 3)
    (r : J → I) (hr : ∀ j, b (r j) = (j,p j))
    {X Y : I → V} {B : Module.End ℂ V}
    (hB : ∀ c, B (combine X c) = combine Y (adjust b p r c)) (j : J) :
    B (X (r j)) = ∑ k, if (b k).1 = j ∧ (b k).2 = p j + 1
      then Y k else 0 := by
  classical
  have h := hB (Pi.single (r j) 1)
  rw [combine_single] at h
  rw [h]
  unfold combine
  apply Finset.sum_congr rfl
  intro k _
  rw [adjust_chosen b p r (r j) (by rw [hr])]
  by_cases he : (b k).1 = j
  · simp [he,ite_smul]
  · have hne : r (b k).1 ≠ r j := by
      intro e
      apply he
      have ee := congrArg b e
      rw [hr,hr] at ee
      exact (Prod.mk.inj ee).1
    simp [he,hne]

theorem other_chosen_offset [Fintype I] {b : I → J × Fin 3} (p : J → Fin 3)
    (r : J → I) (hr : ∀ j, b (r j) = (j,p j))
    {X Y : I → V} {B : Module.End ℂ V}
    (hB : ∀ c, B (combine X c) = combine Y (adjust b p r c))
    (i : I) (hi : (b i).2 = p (b i).1) (hne : i ≠ r (b i).1) :
    B (X i) = 0 := by
  classical
  have h := hB (Pi.single i 1)
  rw [combine_single] at h
  have hz : adjust b p r (Pi.single i 1) = 0 := by
    funext k
    have hki : r (b k).1 ≠ i := by
      intro he
      apply hne
      rw [← he,hr]
    simp [adjust_chosen b p r i hi,hki]
  rw [h,hz,map_zero]

end ATG.Cancellation.GHZ
