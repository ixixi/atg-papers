module

public import ATG.Cancellation.GhzRelations
public import ATG.Cancellation.GhzRoute
public import ATG.Cancellation.GhzDet

/-! How three dependent complements force an integral matching. -/

@[expose] public section
noncomputable section
namespace ATG.Cancellation.GHZ

open Module Submodule

variable {I J K V : Type} [AddCommGroup V] [Module ℂ V]

variable {b : I → J × Fin 3} {t : I → K}

theorem two_fibers (ht : Function.Surjective t)
    (h : ∀ j a, ∃ k, ∀ i, t i = k → (b i).1 = j ∧ (b i).2 ≠ a) (j : J) :
    ∃ f : Bool → K, Function.Injective f ∧ ∀ c i, t i = f c → (b i).1 = j := by
  obtain ⟨k,hk⟩ := h j 0
  obtain ⟨i,hi⟩ := ht k
  obtain ⟨l,hl⟩ := h j (b i).2
  have hn : k ≠ l := fun he => (hl i (hi.trans he)).2 rfl
  refine ⟨fun c => if c then k else l, ?_, ?_⟩
  · intro x y
    cases x <;> cases y <;> simp [hn,hn.symm]
  · intro c i
    cases c
    · exact fun hi => (hl i hi).1
    · exact fun hi => (hk i hi).1

theorem assign_fibers [Fintype J] [Fintype K]
    (ht : Function.Surjective t) (hc : Fintype.card (J × Bool) = Fintype.card K)
    (h : ∀ j a, ∃ k, ∀ i, t i = k → (b i).1 = j ∧ (b i).2 ≠ a) :
    ∃ e : J × Bool ≃ K, ∀ i, (e.symm (t i)).1 = (b i).1 := by
  choose f hf he using two_fibers ht h
  let g : J × Bool → K := fun v => f v.1 v.2
  have hi : Function.Injective g := by
    rintro ⟨j,c⟩ ⟨k,d⟩ hg
    obtain ⟨i,hi⟩ := ht (g (j,c))
    have hj := (he j c i hi).symm.trans (he k d i (hi.trans hg))
    subst k
    exact Prod.ext rfl (hf j hg)
  let e := Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hi,hc⟩)
  exact ⟨e,fun i => (he _ _ i (e.apply_symm_apply (t i)).symm).symm⟩

theorem part_assignment (hb : Function.Surjective b) (ht : Function.Surjective t)
    (h : ∀ j a, ∃ k, ∀ i, t i = k → (b i).1 = j ∧ (b i).2 ≠ a)
    (e : J × Bool ≃ K) (he : ∀ i, (e.symm (t i)).1 = (b i).1) :
    ∃ g : J → Fin 3 → Bool, (∀ j, Function.Surjective (g j)) ∧
      ∀ i, e.symm (t i) = ((b i).1,g (b i).1 (b i).2) := by
  choose r hr using hb
  let g := fun j a => (e.symm (t (r (j,a)))).2
  have eq (i : I) : e.symm (t i) = ((b i).1,g (b i).1 (b i).2) := by
    let j := (b i).1
    let a := (b i).2
    obtain ⟨k,hk⟩ := h j a
    obtain ⟨v,hv⟩ := ht k
    have hq : (e.symm k).1 = j := by rw [← hv,he]; exact (hk v hv).1
    have ne (u : I) (hu : b u = (j,a)) : (e.symm (t u)).2 ≠ (e.symm k).2 := by
      intro h'
      have hk' : t u = k := e.symm.injective (Prod.ext (by rw [he,hu,hq]) h')
      exact (hk u hk').2 (congrArg Prod.snd hu)
    refine Prod.ext (he i) ?_
    change (e.symm (t i)).2 = (e.symm (t (r (j,a)))).2
    have hn := ne i rfl
    have hm := ne _ (hr (j,a))
    exact (show ∀ a b c : Bool, a ≠ c → b ≠ c → a = b by decide) _ _ _ hn hm
  refine ⟨g,?_,eq⟩
  intro j c
  obtain ⟨i,hi⟩ := ht (e (j,c))
  have h' := eq i
  rw [hi,Equiv.symm_apply_apply] at h'
  obtain ⟨hj,hc⟩ := Prod.mk.inj h'
  exact ⟨(b i).2, by rwa [hj,eq_comm]⟩

theorem three_to_two (u : Fin 3 → Bool) (h : Function.Surjective u) :
    ∃ a, ∀ d, (decide (d = a) == u a) = u d := by
  have he : ∀ x y z : Bool, x ≠ y ∨ y ≠ z →
      ∃ a : Fin 3, ∀ d : Fin 3,
        (decide (d = a) == (if a = 0 then x else if a = 1 then y else z)) =
          (if d = 0 then x else if d = 1 then y else z) := by decide
  have hu : u 0 ≠ u 1 ∨ u 1 ≠ u 2 := by
    by_contra! hn
    obtain ⟨d,hd⟩ := h (!(u 2))
    fin_cases d <;> simp [hn.1,hn.2] at hd
  have eq (d : Fin 3) : (if d = 0 then u 0 else if d = 1 then u 1 else u 2) = u d := by
    fin_cases d <;> rfl
  obtain ⟨a,ha⟩ := he _ _ _ hu
  exact ⟨a,fun d => by simpa only [eq] using ha d⟩

theorem three_split [Fintype J] [Fintype K]
    (hb : Function.Surjective b) (ht : Function.Surjective t)
    (hc : Fintype.card (J × Bool) = Fintype.card K)
    (h : ∀ j a, ∃ k, ∀ i, t i = k → (b i).1 = j ∧ (b i).2 ≠ a) :
    ∃ (p : J → Fin 3) (e : J × Bool ≃ K), ∀ i, t i = e (route b p i) := by
  obtain ⟨e,he⟩ := assign_fibers ht hc h
  obtain ⟨g,hg,eq⟩ := part_assignment hb ht h e he
  choose p hp using fun j => three_to_two (g j) (hg j)
  let f := fun u : J × Bool => (u.1,u.2 == g u.1 (p u.1))
  have hf : Function.Involutive f := by
    rintro ⟨j,c⟩
    simp [f, show ∀ c d : Bool, ((c == d) == d) = c by decide]
  refine ⟨p,hf.toPerm.trans e,fun i => ?_⟩
  change t i = e (f (route b p i))
  rw [← Equiv.symm_apply_eq,eq]
  exact Prod.ext rfl (hp _ _).symm

theorem packing_of_deg [Fintype I] [Fintype J] [Fintype K] [FiniteDimensional ℂ V]
    {X Y : I → V} (hx : Blocks X b) (hy : Circuits Y t) (hs : Simple Y)
    (hb : Function.Surjective b) (ht : Function.Surjective t)
    (hc : Fintype.card (J × Bool) = Fintype.card K)
    (h : Degenerates (labelled X) (labelled Y)) :
    Packing (fun j a => count b (j,a)) (count t) := by
  obtain ⟨σ,hσ⟩ := dependent_of_degenerates hs h
  have he (j : J) (a : Fin 3) :=
    hy.contains σ {i | (b i).1 = j ∧ (b i).2 ≠ a} (hσ _ (hx.dependent hb j a))
  obtain ⟨p,e,hi⟩ := three_split hb (ht.comp σ.surjective) hc he
  exact (route_iff b t).mpr ⟨p,e,σ,hi⟩

end ATG.Cancellation.GHZ
