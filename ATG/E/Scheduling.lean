module

public import ATG.E.RateDual

/-! From a static balance to a finite schedule. In a blocked family,
a cycle of dependencies lets us remove one input and one output at each
participating move. This uses no initial stock beyond the given input. -/

@[expose] public section

namespace ATG.Projective
open Finset
noncomputable section

variable {J X : Type}

theorem closed_cycle [DecidableEq J] {T : Finset J} (ht : T.Nonempty)
    (f : J → J) (hf : ∀ j ∈ T, f j ∈ T) :
    ∃ Z : Finset J, Z.Nonempty ∧ Z ⊆ T ∧ Z.image f = Z := by
  classical
  let P := T.powerset.filter fun z => z.Nonempty ∧ z.image f ⊆ z
  have hp : T ∈ P := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),ht,
    image_subset_iff.mpr hf⟩
  obtain ⟨Z,hz,hm⟩ := exists_min_image P Finset.card ⟨T,hp⟩
  obtain ⟨hZ,hne,hs⟩ := mem_filter.mp hz
  have hl := mem_powerset.mp hZ
  exact ⟨Z,hne,hl,eq_of_subset_of_card_le hs (hm _ (mem_filter.mpr
    ⟨mem_powerset.mpr (hs.trans hl),image_nonempty.mpr hne,image_mono f hs⟩))⟩

variable [DecidableEq X]

def CanShorten (M : Stock X → Stock X → Prop) : Prop :=
  ∀ {a b}, M a b → ∀ x y, 0 < a x → 0 < b y →
    M (a-Pi.single x 1) (b-Pi.single y 1)

theorem point_le {u : Stock X} {x : X} (h : 0 < u x) : Pi.single x 1 ≤ u := by
  intro y
  by_cases e : y = x
  · subst y; simpa using (show 1 ≤ u x from h)
  · simp [e]

variable {M C : Stock X → Stock X → Prop} {s t : Stock X} {u v : J → Stock X}
  {T : Finset J}

omit [DecidableEq X] in
theorem blocked_source (h : t + ∑ j ∈ T, u j ≤ s + ∑ j ∈ T, v j)
    (hn : ¬∃ j ∈ T, u j ≤ s) (j : J) (hj : j ∈ T) :
    ∃ x, ∃ k ∈ T, 0 < u j x ∧ 0 < v k x := by
  have hm : ¬ u j ≤ s := fun e => hn ⟨j,hj,e⟩
  rw [Pi.le_def] at hm
  push Not at hm
  obtain ⟨x,hx⟩ := hm
  have hh := h x
  simp only [Pi.add_apply,Finset.sum_apply] at hh
  have he := single_le_sum (f := fun i => u i x) (fun _ _ => Nat.zero_le _) hj
  refine ⟨x,?_⟩
  by_contra! e
  have hz : (∑ k ∈ T, v k x) = 0 :=
    sum_eq_zero fun k hk => Nat.eq_zero_of_le_zero (e k hk (Nat.zero_lt_of_lt hx))
  omega

variable [Fintype X]

set_option maxHeartbeats 800000 in
theorem shorten_cycle (hm : CanShorten M)
    (ht : T.Nonempty) (ha : ∀ j ∈ T, M (u j) (v j))
    (h : t + ∑ j ∈ T, u j ≤ s + ∑ j ∈ T, v j)
    (hn : ¬∃ j ∈ T, u j ≤ s) :
    ∃ a b : J → Stock X, (∀ j ∈ T, M (a j) (b j)) ∧
      (t + ∑ j ∈ T, a j ≤ s + ∑ j ∈ T, b j) ∧
      (∑ j ∈ T, ∑ x, a j x) < ∑ j ∈ T, ∑ x, u j x := by
  classical
  obtain ⟨j₀,h₀⟩ := ht
  obtain ⟨x₀,_⟩ := blocked_source h hn j₀ h₀
  let _ : Nonempty J := ⟨j₀⟩
  let _ : Nonempty X := ⟨x₀⟩
  choose! x f hf hx hv using blocked_source h hn
  obtain ⟨Z,hz,hs,he⟩ := closed_cycle ⟨j₀,h₀⟩ f hf
  have hi : Set.InjOn f Z := card_image_iff.mp (congrArg Finset.card he)
  let g := Function.invFunOn f Z
  have hg (j) (hj : j ∈ Z) : g (f j) = j := hi.leftInvOn_invFunOn hj
  have hp (j) (hj : j ∈ Z) : 0 < v j (x (g j)) := by
    obtain ⟨k,hk,rfl⟩ := mem_image.mp (show j ∈ Z.image f by rwa [he])
    rw [hg _ hk]
    exact hv _ (hs hk)
  let r := fun j => if j ∈ Z then (Pi.single (x j) (1 : ℕ) : Stock X) else 0
  let l := fun j => if j ∈ Z then (Pi.single (x (g j)) (1 : ℕ) : Stock X) else 0
  have hr (j) (hj : j ∈ T) : r j ≤ u j := by
    unfold r
    split
    · exact point_le (hx j hj)
    exact fun _ => Nat.zero_le _
  have hl (j) (_ : j ∈ T) : l j ≤ v j := by
    unfold l
    split
    · exact point_le (hp j ‹_›)
    exact fun _ => Nat.zero_le _
  have eq : (∑ j ∈ T, r j) = ∑ j ∈ T, l j := by
    unfold r l
    rw [sum_ite_mem,sum_ite_mem,inter_eq_right.mpr hs]
    conv_rhs => rw [← he,sum_image hi]
    exact sum_congr rfl fun j hj => by rw [hg j hj]
  refine ⟨fun j => u j - r j,fun j => v j - l j,?_,?_,?_⟩
  · intro j hj
    by_cases hj' : j ∈ Z
    · simp only [r,l,ite_eq_left hj']
      exact hm (ha _ hj) _ _ (hx j hj) (hp j hj')
    simpa [r,l,hj',show ∀ a : Stock X, a-0 = a from fun _ => by ext; simp] using ha j hj
  · have eu : (∑ j ∈ T, (u j - r j)) + (∑ j ∈ T, r j) = ∑ j ∈ T, u j := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun j hj => funext fun y => Nat.sub_add_cancel (hr j hj y)
    have ev : (∑ j ∈ T, (v j - l j)) + (∑ j ∈ T, l j) = ∑ j ∈ T, v j := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun j hj => funext fun y => Nat.sub_add_cancel (hl j hj y)
    rw [← eu,← ev,eq,← add_assoc,← add_assoc] at h
    exact le_of_add_le_add_right h
  · have hle (j) (_ : j ∈ T) (y) (_ : y ∈ univ) : (u j - r j) y ≤ u j y := Nat.sub_le ..
    obtain ⟨j,hj⟩ := hz
    have hp' := hx j (hs hj)
    exact Finset.sum_lt_sum (fun k hk => sum_le_sum (hle k hk))
      ⟨j,hs hj, Finset.sum_lt_sum (hle j (hs hj)) ⟨x j,mem_univ _,by simp [r,hj]; omega⟩⟩

omit [Fintype X] [DecidableEq X] in
theorem Exec.prepend {h : ℕ} {u : Stock X} (hc : ParallelRule C) (e : C s u)
    (a : Exec C h u t) : Exec C (h+1) s t := by
  induction a with
  | zero hz => exact .step (.zero le_rfl) (hc.trim e hz)
  | step _ b ih => exact .step (ih e) b

/-- One stage per initial move suffices, even if the static balance has cycles. -/
theorem schedule (hc : ParallelRule C) (hm : CanShorten M)
    (hr : ∀ {a b}, M a b → C a b)
    (ha : ∀ j ∈ T, M (u j) (v j))
    (h : t + ∑ j ∈ T, u j ≤ s + ∑ j ∈ T, v j) : Exec C T.card s t := by
  classical
  generalize hn : T.card + (∑ j ∈ T, ∑ x, u j x) = n
  induction n using Nat.strong_induction_on generalizing s T u v with
  | ind n ih =>
    by_cases ht : T.Nonempty
    · by_cases he : ∃ j ∈ T, u j ≤ s
      · obtain ⟨j,hj,hj'⟩ := he
        have he' : s - u j + u j = s := funext fun x => Nat.sub_add_cancel (hj' x)
        have hs : C s (s-u j+v j) := by
          have h' := hc.sum (hc.thin (le_refl (s-u j))) (hr (ha j hj))
          rwa [he'] at h'
        have h' : t + ∑ i ∈ T.erase j, u i ≤ s-u j+v j + ∑ i ∈ T.erase j, v i := by
          rw [← sum_erase_add T u hj,← sum_erase_add T v hj] at h
          intro x
          have hjx := hj' x
          have hx := h x
          simp only [Pi.add_apply,Pi.sub_apply] at hx ⊢
          omega
        have hn' : (T.erase j).card + (∑ i ∈ T.erase j, ∑ x, u i x) < n := by
          rw [← hn,← sum_erase_add T (fun i => ∑ x, u i x) hj,card_erase_of_mem hj]
          have := card_pos.mpr ht
          omega
        have he'' : T.card = (T.erase j).card + 1 := by
          rw [card_erase_of_mem hj]; have := card_pos.mpr ht; omega
        rw [he'']
        exact (ih _ hn' (fun i hi => ha i (mem_erase.mp hi).2) h' rfl).prepend hc hs
      obtain ⟨a,b,ha',hb,lt⟩ := shorten_cycle hm ht ha h he
      exact ih _ (show T.card + (∑ j ∈ T, ∑ x, a j x) < n by omega) ha' hb rfl
    · rw [not_nonempty_iff_eq_empty.mp ht] at h ⊢
      exact .zero (by simpa using h)

omit [DecidableEq X] in
theorem move_count (ha : ∀ j ∈ T, (∑ x, u j x) = (∑ x, v j x) + 1)
    (h : t + ∑ j ∈ T, u j ≤ s + ∑ j ∈ T, v j) :
    (∑ x, t x) + T.card ≤ ∑ x, s x := by
  have he := sum_le_sum (s := univ) (fun x _ => h x)
  simp only [Pi.add_apply,Finset.sum_apply,sum_add_distrib] at he
  rw [sum_comm (s := univ) (t := T),sum_comm (s := univ) (t := T),
    sum_congr rfl ha,sum_add_distrib] at he
  simp only [sum_const,smul_eq_mul,mul_one] at he
  omega

end
end ATG.Projective
