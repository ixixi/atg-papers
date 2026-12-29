module

public import ATG.Graphs.EntropyGap
public import ATG.B.Cycle

/-! Uniform extraction of any finite simple bipartite graph from powers
of the three-edge path. A second copy of the row coordinates keeps the
weight of the right word constant, even for an irregular graph. -/

@[expose] public section
noncomputable section
namespace ATG.Graphs

open ATG.Types ATG.B.Cycle Finset
open scoped Classical

variable {E I J : Type} {x y z : ℝ}

abbrev Positions (I J : Type) := (I × Bool) ⊕ J
abbrev Bits (T : Type) := T → Bool

def marked (J : Type) (i : I) : Bits (Positions I J)
  | .inl (k,b) => decide (k=i ∧ b=false)
  | .inr _ => false

def encoded (G : I → J → Prop) (j : J) : Bits (Positions I J)
  | .inl (k,false) => decide (¬ G k j)
  | .inl (k,true) => decide (G k j)
  | .inr t => decide (t=j)

theorem marked_injective (J : Type) : Function.Injective (marked (I:=I) J) := by
  intro i j h
  simpa [marked] using congrFun h (.inl (i,false))

theorem encoded_injective (G : I → J → Prop) : Function.Injective (encoded G) := by
  intro i j h
  simpa [encoded] using congrFun h (.inr i)

def supportOf (l : E → I) (r : E → J) (i : I) (j : J) : Prop :=
  ∃ e, l e = i ∧ r e = j

def wordEdge (l : E → I) (r : E → J) (e : E) :=
  (marked J (l e), encoded (supportOf l r) (r e))

theorem wordEdge_injective (l : E → I) (r : E → J)
    (h : Function.Injective (fun e => (l e, r e))) : Function.Injective (wordEdge l r) := by
  intro e d he
  exact h (Prod.ext (marked_injective J (congrArg Prod.fst he))
    (encoded_injective (supportOf l r) (congrArg Prod.snd he)))

def wordLaw (T : Type) [Fintype T] (z x y : ℝ) (w : Bits T × Bits T) : ℝ :=
  ∏ t, cell z x y (w.1 t) (w.2 t)

theorem wordLaw_mem (T : Type) [Fintype T] [DecidableEq T] (hz : 0 ≤ z) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hs : z+x+y = 1) : wordLaw T z x y ∈ laws (Bits T × Bits T) := by
  constructor
  · intro w
    apply prod_nonneg
    intro k _
    cases w.1 k <;> cases w.2 k <;> simp [cell,hz,hx,hy]
  · rw [Fintype.sum_prod_type]
    have h (u : Bits T) :
        (∑ v : Bits T, wordLaw T z x y (u,v)) = ∏ k, ∑ b, cell z x y (u k) b := by
      rw [Fintype.prod_sum]
      rfl
    simp only [h]
    rw [← Fintype.prod_sum (fun (_ : T) (a : Bool) => ∑ b, cell z x y a b)]
    have h1 : ∑ a, ∑ b, cell z x y a b = 1 := by
      simp only [Fintype.sum_bool, cell]
      linarith
    simp only [h1, prod_const_one]

variable [Fintype I] [Fintype J]

def edgeMass (I J : Type) [Fintype I] [Fintype J] (z x y : ℝ) : ℝ :=
  (x*y * (z*y)^(Fintype.card I - 1)) * (y * z^(Fintype.card J - 1))

theorem test_mass (G : I → J → Prop) (i : I) (j : J) (z x y : ℝ) :
    wordLaw (Positions I J) z x y (marked J i,encoded G j) =
      if G i j then edgeMass I J z x y else 0 := by
  by_cases h : G i j
  · rw [ite_eq_left h]
    unfold wordLaw
    rw [Fintype.prod_sum_type, Fintype.prod_prod_type]
    let f (k : I) := ∏ b, cell z x y (marked J i (.inl (k,b))) (encoded G j (.inl (k,b)))
    let g (t : J) := cell z x y (marked J i (.inr t)) (encoded G j (.inr t))
    change (∏ k, f k) * (∏ t, g t) = _
    rw [← mul_prod_erase _ f (mem_univ i), ← mul_prod_erase _ g (mem_univ j)]
    have hf (k) (hk : k ∈ univ.erase i) : f k = z*y := by
      have hn := (mem_erase.mp hk).1
      by_cases ha : G k j <;>
        simp [f,marked,encoded, hn, ha,cell,mul_comm]
    have hg (t) (ht : t ∈ univ.erase j) : g t = z := by
      simp [g,marked,encoded,(mem_erase.mp ht).1,cell]
    rw [prod_congr rfl hf, prod_congr rfl hg]
    simp [f,g,marked,encoded,h,cell,edgeMass,mul_comm]
  rw [ite_eq_right h]
  exact prod_eq_zero (mem_univ (.inl (i,false))) (by simp [marked,encoded,h,cell])

def test {T U : Type} (a : T → U) (u : U) : ℝ :=
  if u ∈ Set.range a then 1 else 0

theorem test_mem {T U : Type} (a : T → U) (u : U) : test a u ∈ Set.Icc (0:ℝ) 1 := by
  unfold test
  split <;> simp

variable [Fintype E] [Nonempty E]

theorem selection_identity (l : E → I) (r : E → J)
    (h : Function.Injective (fun e => (l e,r e))) (z x y : ℝ)
    (w : Bits (Positions I J) × Bits (Positions I J)) :
    wordLaw _ z x y w * test (marked (I:=I) J) w.1 * test (encoded (supportOf l r)) w.2 =
    (Fintype.card E * edgeMass I J z x y) * marginal (wordEdge l r) (flat E) w := by
  by_cases he : w ∈ Set.range (wordEdge l r)
  · obtain ⟨e,rfl⟩ := he
    have h₁ : marked J (l e) ∈ Set.range (marked J) := ⟨_,rfl⟩
    have h₂ : encoded (supportOf l r) (r e) ∈ Set.range (encoded (supportOf l r)) := ⟨_,rfl⟩
    have h₃ : supportOf l r (l e) (r e) := ⟨e,rfl,rfl⟩
    have hm : marginal (wordEdge l r) (flat E) (wordEdge l r e) = (Fintype.card E:ℝ)⁻¹ := by
      simp [marginal,(wordEdge_injective l r h).eq_iff,flat]
    rw [hm,wordEdge,test_mass,ite_eq_left h₃]
    have hc : (0:ℝ)< Fintype.card E := by exact_mod_cast Fintype.card_pos
    simp [test,h₁,h₂]
    field_simp
  have hm : marginal (wordEdge l r) (flat E) w = 0 :=
    sum_eq_zero fun e _ => ite_eq_right (fun h => he ⟨e,h⟩)
  rw [hm,mul_zero]
  rcases w with ⟨u,v⟩
  by_cases hu : u ∈ Set.range (marked (I:=I) J)
  · by_cases hv : v ∈ Set.range (encoded (supportOf l r))
    · obtain ⟨i,rfl⟩ := hu
      obtain ⟨j,rfl⟩ := hv
      have h₃ : ¬ supportOf l r i j := by
        rintro ⟨e,rfl,rfl⟩
        exact he ⟨e,rfl⟩
      rw [test_mass,ite_eq_right h₃,zero_mul,zero_mul]
    simp [test,hv]
  simp [test,hu]

theorem success_pos (E I J : Type) [Fintype E] [Nonempty E] [Fintype I] [Fintype J]
    (hz : 0 < z) (hx : 0 < x) (hy : 0 < y) :
    0 < Fintype.card E * edgeMass I J z x y := by
  have h : 0 < Fintype.card E := Fintype.card_pos
  unfold edgeMass
  positivity

/-- Without assuming anything about tensor prices, the two local tests
extract the uniform edge law and the displayed acceptance probability. -/
theorem extract_flat (l : E → I) (r : E → J)
    (h : Function.Injective (fun e => (l e,r e)))
    (hz : 0 < z) (hx : 0 < x) (hy : 0 < y) (hs : z+x+y = 1) :
    let P := wordLaw (Positions I J) z x y
    let t := Fintype.card E * edgeMass I J z x y
    let Q := marginal (wordEdge l r) (flat E)
    P ∈ laws _ ∧ Q ∈ laws _ ∧ 0 < t ∧
      ∀ w, P w * test (marked (I:=I) J) w.1 * test (encoded (supportOf l r)) w.2 =
        t * Q w :=
  ⟨wordLaw_mem (Positions I J) hz.le hx.le hy.le hs, marginal_mem (wordEdge l r) flat_law,
    success_pos E I J hz hx hy,
    selection_identity l r h z x y⟩

theorem transfer_flat (l : E → I) (r : E → J)
    (h : Function.Injective (fun e => (l e,r e)))
    (hz : 0 < z) (hx : 0 < x) (hy : 0 < y) (hs : z+x+y = 1)
    (F : (Bits (Positions I J) × Bits (Positions I J) → ℝ) → ℝ)
    (hF : ∀ w ∈ laws _, 0 ≤ F w)
    (h₁ : MarginalConcave Prod.fst F) (h₂ : MarginalConcave Prod.snd F) :
    (Fintype.card E * edgeMass I J z x y) * F (marginal (wordEdge l r) (flat E)) ≤
      F (wordLaw _ z x y) := by
  obtain ⟨hp,hq,ht,h'⟩ := extract_flat l r h hz hx hy hs
  exact two_tests hp (test_mem (marked (I:=I) J)) (test_mem (encoded (supportOf l r))) hq ht h' hF h₁ h₂

end ATG.Graphs
