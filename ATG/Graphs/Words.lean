module

public import ATG.Graphs.Matching
public import ATG.Types.Entropy
public import Mathlib.GroupTheory.Perm.DomMulAct
public import Mathlib.GroupTheory.GroupAction.Quotient

/-! Exact type classes. A position can belong to any finite type, which
lets us concatenate words without arithmetic casts on the positions. -/

@[expose] public section
noncomputable section
namespace ATG.Graphs

open ATG.Types Finset Equiv MulAction Real
open scoped Classical

variable {D E I : Type}

def permWord (x : D → I) (g : Perm D) : D → I := x ∘ g.symm

theorem perm_homogeneous (x : D → I) : Homogeneous (permWord x) := by
  intro g a b h
  exact congrArg (· ∘ g.symm) h

variable [Fintype D] [Fintype E]

def tally (x : D → I) (i : I) : ℕ := Fintype.card {d // x d = i}

def empirical (x : D → I) (i : I) : ℝ := tally x i / (Fintype.card D : ℝ)

theorem tally_congr (x : D → I) (y : E → I) (e : D ≃ E) (h : ∀ d, y (e d) = x d) :
    tally x = tally y := by
  funext i
  exact Fintype.card_congr (subtypeEquiv e (fun d => by rw [h]))

theorem tally_equiv {x : D → I} {y : E → I} (h : tally x = tally y) :
    ∃ e : D ≃ E, ∀ d, y (e d) = x d := by
  let e := fun i => Fintype.equivOfCardEq
    (show Fintype.card {d // x d = i} = Fintype.card {d // y d = i} from congrFun h i)
  exact ⟨ofFiberEquiv e,ofFiberEquiv_map e⟩

theorem permWord_iff (x y : D → I) :
    y ∈ Set.range (permWord x) ↔ tally y = tally x := by
  constructor
  · rintro ⟨g,rfl⟩
    exact tally_congr _ _ g.symm (fun d => rfl)
  intro h
  obtain ⟨e,he⟩ := tally_equiv h
  exact ⟨e.symm,funext he⟩

variable [Fintype I]

theorem tally_sum (x : D → I) : ∑ i, tally x i = Fintype.card D := by
  simpa [tally, Fintype.card_subtype] using sum_fiberwise univ x (fun _ => (1:ℕ))

theorem empirical_mem [Nonempty D] (x : D → I) : empirical x ∈ laws I := by
  have hd : (0:ℝ) < Fintype.card D := by exact_mod_cast Fintype.card_pos
  exact ⟨fun i => by unfold empirical; positivity,by
    simp [empirical,← sum_div,←Nat.cast_sum,tally_sum,hd.ne']⟩

theorem perm_volume [DecidableEq D] (x : D → I) :
    volume (permWord x) * (∏ i, (tally x i).factorial) = (Fintype.card D).factorial := by
  let G := (Perm D)ᵈᵐᵃ
  let : Fintype G := Fintype.ofEquiv _ DomMulAct.mk
  have ho : volume (permWord x) = Fintype.card (orbit G x) := by
    have he : (↑(univ.image (permWord x)) : Set (D → I)) = orbit G x := by
      ext y
      constructor
      · intro h
        obtain ⟨g,_,rfl⟩ := mem_image.mp h
        exact ⟨DomMulAct.mk g.symm,rfl⟩
      rintro ⟨g,rfl⟩
      exact mem_image.mpr ⟨(DomMulAct.mk.symm g).symm,mem_univ _,rfl⟩
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq,← he,Set.ncard_coe_finset]
    unfold volume
    congr!
  have hs : Fintype.card (stabilizer G x) = ∏ i, (tally x i).factorial := by
    refine Eq.trans ?_ (DomMulAct.stabilizer_card x)
    exact Fintype.card_congr (subtypeEquiv DomMulAct.mk.symm (fun _ => Iff.rfl))
  rw [ho,← hs, card_orbit_mul_card_stabilizer_eq_card_group,
    Fintype.card_congr DomMulAct.mk.symm, Fintype.card_perm]

end ATG.Graphs
