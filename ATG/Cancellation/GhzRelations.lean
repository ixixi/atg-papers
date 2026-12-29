module

public import ATG.Cancellation.GhzPresentation
public import ATG.Cancellation.GhzCopies

/-! The two families of labelled columns and their dependencies. -/

@[expose] public section
noncomputable section
namespace ATG.Cancellation.GHZ

open Module Submodule

variable {I J K V : Type} [AddCommGroup V] [Module ℂ V]

/-- A list presented by the three-part blocks. -/
def Blocks [Fintype I] (X : I → V) (b : I → J × Fin 3) : Prop :=
  ∀ c, combine X c = 0 ↔ ∃ d : J → Fin 3 → ℂ, (∀ j, ∑ a, d j a = 0) ∧
    ∀ i, c i = d (b i).1 (b i).2

/-- A normalized direct sum of circuits. -/
def Circuits [Fintype I] (Y : I → V) (t : I → K) : Prop :=
  ∀ c, combine Y c = 0 ↔ ∃ d : K → ℂ, ∀ i, c i = d (t i)

theorem count_le [Fintype I] (f : I → J) (j : J)
    (s : Finset I) (h : ∀ i, f i = j → i ∈ s) : count f j ≤ s.card := by
  classical
  rw [count, Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact Finset.card_le_card fun i hi => h i (Finset.mem_filter.mp hi).2

theorem count_two [Fintype I] (f : I → J) (a b : J) (hab : a ≠ b)
    (s : Finset I) (ha : ∀ i, f i = a → i ∈ s) (hb : ∀ i, f i = b → i ∈ s) :
    count f a + count f b ≤ s.card := by
  classical
  simp only [count,Nat.card_eq_fintype_card,Fintype.card_subtype]
  rw [← Finset.card_union_of_disjoint]
  · apply Finset.card_le_card
    intro i hi
    rcases Finset.mem_union.mp hi with h|h
    · exact ha i (Finset.mem_filter.mp h).2
    · exact hb i (Finset.mem_filter.mp h).2
  · exact Finset.disjoint_left.mpr fun i hi hj =>
      hab ((Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hj).2)

variable [Fintype I] {X Y : I → V} {b : I → J × Fin 3} {t : I → K}

theorem simple_of_small (h : ∀ (s : Finset I) (c : I → ℂ), s.card ≤ 2 →
    combine X c = 0 → (∀ i, c i ≠ 0 → i ∈ s) → ∀ i, c i = 0) : Simple X := by
  classical
  constructor
  · intro i hi
    have he := h {i} (Pi.single i 1) (by simp) (by rw [combine_single,hi]) (by
      intro j hj
      by_contra h'
      simp [show j ≠ i by simpa using h'] at hj) i
    simp at he
  · intro i j hij a ha
    have he := h {i,j} (Pi.single i 1 - a • Pi.single j 1)
      (by simp [hij]) (by rw [map_sub,map_smul,combine_single,combine_single,ha,sub_self]) (by
        intro k hk
        by_contra h'
        simp at h'
        simp [h'.1,h'.2] at hk) i
    simp [hij] at he

theorem Circuits.simple (h : Circuits Y t) (hs : ∀ k, 3 ≤ count t k) : Simple Y := by
  apply simple_of_small
  intro s c hc he hmem i
  obtain ⟨d,hd⟩ := (h c).mp he
  by_contra hi
  have hl := count_le t (t i) s fun j hj => hmem j (by rwa [hd,hj,← hd])
  exact absurd ((hs _).trans (hl.trans hc)) (by decide)

theorem Blocks.simple (h : Blocks X b)
    (hs : ∀ j a d, a ≠ d → 3 ≤ count b (j,a) + count b (j,d)) : Simple X := by
  apply simple_of_small
  intro s c hc he hmem i
  obtain ⟨d,hz,hd⟩ := (h c).mp he
  by_contra hi
  rw [hd] at hi
  obtain ⟨a,ha,ht⟩ : ∃ a, (b i).2 ≠ a ∧ d (b i).1 a ≠ 0 := by
    by_contra! hn
    have hh := hz (b i).1
    rw [Finset.sum_eq_single (b i).2] at hh
    · exact hi hh
    · exact fun a _ ha => hn a ha.symm
    · simp
  have hl := count_two b ((b i).1,(b i).2) ((b i).1,a)
    (fun e => ha (congrArg Prod.snd e)) s
    (fun k hk => hmem k (by rwa [hd,hk])) (fun k hk => hmem k (by rwa [hd,hk]))
  exact absurd ((hs _ _ _ ha).trans (hl.trans hc)) (by decide)

theorem dependent_iff (X : I → V) (s : Set I) :
    ¬LinearIndependent ℂ (fun i : s => X i) ↔
      ∃ c, combine X c = 0 ∧ (∃ i, c i ≠ 0) ∧ ∀ i, c i ≠ 0 → i ∈ s := by
  classical
  rw [Fintype.linearIndependent_iff]
  push Not
  constructor
  · rintro ⟨u,hu,i,hi⟩
    let c := fun i => if h : i ∈ s then u ⟨i,h⟩ else 0
    refine ⟨c, ?_, ⟨i,by simp [c,hi]⟩, ?_⟩
    · change ∑ i, c i • X i = 0
      rw [← Fintype.sum_subtype_add_sum_subtype (fun i => i ∈ s)]
      have hz (j : {i // i ∉ s}) : c j = 0 := by simp [c,j.2]
      have hu' (j : s) : c j = u j := by simp [c]
      simp only [hz,hu',zero_smul,Finset.sum_const_zero,add_zero]
      exact hu
    · exact fun j hj => by by_contra hh; simp [c,hh] at hj
  · rintro ⟨c,hc,⟨i,hi⟩,hs⟩
    refine ⟨fun j => c j, ?_, ⟨i,hs i hi⟩,hi⟩
    change ∑ i, c i • X i = 0 at hc
    rw [← Fintype.sum_subtype_add_sum_subtype (fun i => i ∈ s)] at hc
    have hz (j : {i // i ∉ s}) : c j = 0 := by_contra fun hj => j.2 (hs _ hj)
    simpa [hz] using hc

theorem Blocks.dependent (h : Blocks X b) (hb : Function.Surjective b) (j : J) (a : Fin 3) :
    ¬LinearIndependent ℂ (fun i : {i // (b i).1 = j ∧ (b i).2 ≠ a} => X i) := by
  classical
  let v : Fin 3 → ℂ := fun d => if d = a then 0 else if d = a+1 then 1 else -1
  have hz : ∑ d, v d = 0 := by
    fin_cases a <;> simp [v, Fin.sum_univ_three]
  let u := fun k d => if k = j then v d else 0
  apply (dependent_iff X {i | (b i).1 = j ∧ (b i).2 ≠ a}).mpr
  refine ⟨fun i => u (b i).1 (b i).2, (h _).mpr ⟨u,?_,fun i => rfl⟩,?_,?_⟩
  · intro k
    by_cases hk : k = j <;> simp [u,hk,hz]
  · obtain ⟨i,hi⟩ := hb (j,a+1)
    exact ⟨i, by simp [u,v,hi]⟩
  · intro i hi
    change (b i).1 = j ∧ (b i).2 ≠ a
    simp [u,v] at hi
    exact ⟨hi.1,hi.2.1⟩

theorem Circuits.contains (h : Circuits Y t) (σ : Equiv.Perm I) (s : Set I)
    (hs : ¬LinearIndependent ℂ (fun i : s => Y (σ i))) :
    ∃ k, ∀ i, t (σ i) = k → i ∈ s := by
  obtain ⟨c,hc,⟨i,hi⟩,hm⟩ := (dependent_iff (Y ∘ σ) s).mp hs
  have he : combine Y (c ∘ σ.symm) = 0 := by
    change ∑ i, c (σ.symm i) • Y i = 0
    rw [← Equiv.sum_comp σ]
    simpa [combine] using hc
  obtain ⟨d,hd⟩ := (h _).mp he
  have eq (j : I) : c j = d (t (σ j)) := by simpa using hd (σ j)
  exact ⟨t (σ i),fun j hj => hm j (by rwa [eq, hj, ← eq])⟩

end ATG.Cancellation.GHZ
