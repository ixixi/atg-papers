module

public import ATG.E.StaticBalance

/-! Aggregate line losses and saturated integral flows. Each letter is an
incidence, including when distinct letters share a site. -/

@[expose] public section

namespace ATG.Projective
open Finset
noncomputable section

variable {K : Type*} [Field K] {I X : Type} [Fintype I] [DecidableEq X]
  {A : I → Type} [∀ i, Fintype (A i)]
  {D : ∀ i, A i → Plane K} {E : ∀ i, A i → X}

def gathered (E : ∀ i, A i → X) (f : ∀ i, Stock (A i)) : Stock X :=
  ∑ i, scatter (E i) (f i)

def Spread (L : Stock I) : ∀ i, Stock (A i) := fun i _ => L i

def LineFlow (E : ∀ i, A i → X) (s t : Stock X) (L : Stock I)
    (f : ∀ i, Stock (A i)) : Prop :=
  (∀ i a, f i a ≤ 2 * L i) ∧
  (∀ i, (∑ a, f i a) = (Fintype.card (A i)+1)*L i) ∧
  t + gathered E f = s + gathered E (Spread L)

def HasFlow (E : ∀ i, A i → X) (s t : Stock X) : Prop :=
  ∃ L f, LineFlow E s t L f

variable {s t u v : Stock X} {L : Stock I} {f : ∀ i, Stock (A i)}

theorem gathered_add (E : ∀ i, A i → X) (f g : ∀ i, Stock (A i)) :
    gathered E (f+g) = gathered E f + gathered E g := by
  funext x
  simp only [gathered,Finset.sum_apply,scatter,Pi.add_apply,← sum_add_distrib]
  exact sum_congr rfl fun i _ => sum_congr rfl fun a _ => by split <;> simp

theorem HasFlow.add (ha : HasFlow E s t) (hb : HasFlow E u v) : HasFlow E (s+u) (t+v) := by
  obtain ⟨L,f,hf,hs,he⟩ := ha
  obtain ⟨M,g,hg,ht,hd⟩ := hb
  refine ⟨L+M,f+g,fun i a => ?_,fun i => ?_,?_⟩
  · simpa only [Pi.add_apply,mul_add] using Nat.add_le_add (hf i a) (hg i a)
  · simp only [Pi.add_apply,sum_add_distrib,hs,ht,mul_add]
  · rw [show (Spread (L+M) : ∀ i, Stock (A i)) = Spread L + Spread M by rfl,
      gathered_add,gathered_add]
    convert congrArg₂ (· + ·) he hd using 1 <;> ac_rfl

theorem flow_zero (E : ∀ i, A i → X) : HasFlow E 0 0 :=
  ⟨0,0,by simp [LineFlow]; rfl⟩

theorem flow_sum {J : Type} [Fintype J] {a b : J → Stock X}
    (h : ∀ j, HasFlow E (a j) (b j)) : HasFlow E (∑ j, a j) (∑ j, b j) := by
  classical
  suffices ∀ S : Finset J, HasFlow E (∑ j ∈ S, a j) (∑ j ∈ S, b j) from this _
  intro S
  induction S using Finset.induction_on with
  | empty => simpa using flow_zero E
  | @insert j S hj ih =>
    rw [sum_insert hj,sum_insert hj]
    exact (h j).add ih

theorem flow_single (E : ∀ i, A i → X) (i : I) {a b : Stock (A i)} {n : ℕ}
    (hs : (∑ z, a z) = (∑ z, b z)+n) (hb : ∀ z, a z ≤ b z+n ∧ b z ≤ a z+n) :
    HasFlow E (scatter (E i) a) (scatter (E i) b) := by
  classical
  let r := fun z => a z + n - b z
  have hr (z) : b z + r z = a z + n := Nat.add_sub_of_le (hb z).2
  let L : Stock I := Pi.single i n
  let f : ∀ j, Stock (A j) := Pi.single i r
  have hz (j) (h : j ≠ i) : f j = 0 := Pi.single_eq_of_ne h _
  have hl (j) (h : j ≠ i) : L j = 0 := Pi.single_eq_of_ne h _
  have hfi : f i = r := Pi.single_eq_same ..
  have hli : L i = n := Pi.single_eq_same ..
  refine ⟨L,f,fun j z => ?_,fun j => ?_,?_⟩
  · by_cases hj : j = i
    · subst j; rw [hfi,hli]; have := hr z; have := (hb z).1; omega
    · simp [hz j hj]
  · by_cases hj : j = i
    · subst j; rw [hfi,hli]
      have h := sum_congr (s₁ := univ) rfl fun z _ => hr z
      simp only [sum_add_distrib,sum_const,card_univ,smul_eq_mul] at h
      rw [add_mul,one_mul]; omega
    · simp [hz j hj,hl j hj]
  · have he : gathered E f = scatter (E i) r := by
      rw [gathered,Fintype.sum_eq_single i,hfi]
      intro j hj; ext; simp [hz j hj,scatter]
    have hd : gathered E (Spread L) = scatter (E i) (fun _ => n) := by
      rw [gathered,Fintype.sum_eq_single i]
      · ext; simp [scatter,Spread,hli]
      intro j hj; ext; simp [Spread,hl j hj,scatter]
    rw [he,hd]
    funext x
    simp only [scatter,Pi.add_apply,← sum_add_distrib]
    exact sum_congr rfl fun z _ => by split <;> simp [hr]

variable [∀ i, DecidableEq (A i)]

theorem bundle_flow (h : Bundle (UnitLoss E) s t) : HasFlow E s t := by
  obtain ⟨J,_,u,v,h,rfl,rfl⟩ := h
  apply flow_sum
  intro j
  obtain ⟨i,B,C,hc,ha,hb⟩ := h j
  rw [ha,hb]
  apply flow_single E i (n := 1)
  · simp [unitList,hc]
  · intro z; simp [unitList]; split_ifs <;> decide

variable [Fintype X]

theorem drop_flow (hc : ∀ x, ∃ i a, E i a = x) (s : Stock X) : HasFlow E s 0 := by
  have hs : s = ∑ x, Pi.single x (s x) := by
    funext y
    simp [Finset.sum_apply,Pi.single_apply]
  rw [hs,← sum_const_zero (s := (univ : Finset X)) (M := Stock X)]
  apply flow_sum
  intro x
  obtain ⟨i,a,ha⟩ := hc x
  have he : scatter (E i) (Pi.single a (s x)) = Pi.single x (s x) := by
    funext y
    rw [← ha]
    rw [scatter,Fintype.sum_eq_single a]
    · simp [Pi.single_apply,eq_comm]
    · intro z hz; simp [hz]
  have hz : scatter (E i) 0 = 0 := by ext; simp [scatter]
  rw [← he,← hz]
  apply flow_single E i (n := s x)
  · simp [Pi.single_apply]
  · intro z; simp [Pi.single_apply]; split <;> simp

theorem Balanced.flow (hc : ∀ x, ∃ i a, E i a = x) (h : Balanced E s t) : HasFlow E s t := by
  obtain ⟨a,b,hb,hle⟩ := h
  obtain ⟨c,hc'⟩ := exists_add_of_le hle
  obtain ⟨L,f,hf,hs,he⟩ := (bundle_flow hb).add (drop_flow hc c)
  refine ⟨L,f,hf,hs,?_⟩
  funext x
  have hh := congrFun he x
  have hh' := congrFun hc' x
  simp only [Pi.add_apply,Pi.zero_apply] at *
  omega

omit [Fintype X] in
theorem LineFlow.balance (h : LineFlow E s t L f) : Balanced E s t := by
  classical
  have hm (i : I) : Balanced E (scatter (E i) (f i)) (scatter (E i) (Spread L i)) := by
    apply pieces_balance E i
    apply alphabet_split (L := L i)
    · simp [h.2.1,Spread,add_mul]
    · intro a; simp only [Spread]; have := h.1 i a; omega
  have hg : Balanced E (gathered E f) (gathered E (Spread L)) := by
    suffices ∀ S : Finset I, Balanced E (∑ i ∈ S, scatter (E i) (f i))
        (∑ i ∈ S, scatter (E i) (Spread L i)) from this _
    intro S
    induction S using Finset.induction_on with
    | empty => simp only [sum_empty]; exact balance_thin le_rfl
    | @insert i S hi ih =>
      rw [sum_insert hi,sum_insert hi]
      exact (hm i).parallel ih
  obtain ⟨a,b,ha,hb⟩ := hg
  refine ⟨a,b,ha,fun x => ?_⟩
  have hh := hb x
  have hh' := congrFun h.2.2 x
  simp only [Pi.add_apply] at *
  omega

theorem flow_iff (hd : Directions D) (hc : ∀ x, ∃ i a, E i a = x) :
    HasFlow E s t ↔ ∃ n, Exec (Simultaneous E D) n s t := by
  constructor
  · rintro ⟨_,_,h⟩
    obtain ⟨n,he,_⟩ := (static_iff hd).mp h.balance
    exact ⟨n,he⟩
  · rintro ⟨_,h⟩
    exact (execution_balance hd h).flow hc

end
end ATG.Projective
