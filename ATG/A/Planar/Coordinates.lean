module

public import ATG.A.Planar.Network

/-! Equivalence with ordinary tensor coordinates. Each leaf gives one
coordinate. Agreement at a point means agreement in the entire fiber. -/

@[expose] public section
noncomputable section
namespace ATG.A.Network

variable {I J L M : Type} {s : Shape I} {t : Shape J}

/-- A finite list of sites, possibly with repetitions, representing a shape. -/
structure Coordinates (s : Shape I) where
  Slots : Type
  slotsFinite : Fintype Slots
  site : Slots → Point
  Leg : Slots → Type
  legFinite : ∀ i, Fintype (Leg i)
  code : I ≃ (∀ i, Leg i)
  agree (p : Point) (x y : I) : Agree p s x y ↔ ∀ i, site i = p → code x i = code y i

def sumCode {A : L → Type} {B : M → Type} (e : I ≃ ∀ i, A i) (f : J ≃ ∀ i, B i) :
    (I × J) ≃ (∀ i : L ⊕ M, Sum.elim A B i) where
  toFun x := fun i => match i with
    | .inl l => e x.1 l
    | .inr m => f x.2 m
  invFun y := (e.symm (fun l => y (.inl l)), f.symm (fun m => y (.inr m)))
  left_inv x := by
    exact Prod.ext (e.symm_apply_apply _) (f.symm_apply_apply _)
  right_inv y := by
    funext i
    cases i with
    | inl l => exact congrFun (e.apply_symm_apply (fun l => y (.inl l))) l
    | inr m => exact congrFun (f.apply_symm_apply (fun m => y (.inr m))) m

def copyCode {A : L → Type} (e : I ≃ ∀ i, A i) (n : ℕ) :
    (Fin n → I) ≃ (∀ i : Fin n × L, A i.2) where
  toFun x i := e (x i.1) i.2
  invFun y i := e.symm (fun j => y (i,j))
  left_inv x := by funext i; exact e.symm_apply_apply (x i)
  right_inv y := by
    funext i
    exact congrFun (e.apply_symm_apply (fun j => y (i.1,j))) i.2

def coordinates {I : Type} : (s : Shape I) → Coordinates s
  | @Shape.leg I _ p =>
    ⟨Unit, inferInstance, fun _ => p, fun _ => I, fun _ => inferInstance,
      ⟨fun x _ => x, fun f => f (), fun _ => rfl, fun _ => rfl⟩, by
        intro q x y
        simp [Agree,eq_comm]⟩
  | .pair s t =>
    let a := coordinates s
    let b := coordinates t
    ⟨a.Slots ⊕ b.Slots, by letI := a.slotsFinite; letI := b.slotsFinite; exact inferInstance,
      Sum.elim a.site b.site, Sum.elim a.Leg b.Leg, fun i => by
        cases i with
        | inl l => exact a.legFinite l
        | inr l => exact b.legFinite l,
      sumCode a.code b.code, by
        intro p x y
        rw [Agree,a.agree,b.agree]
        constructor
        · rintro ⟨ha,hb⟩ (i|j)
          · exact ha i
          · exact hb j
        · exact fun h => ⟨fun i => h (.inl i),fun j => h (.inr j)⟩⟩
  | .copies n s =>
    let a := coordinates s
    ⟨Fin n × a.Slots, by letI := a.slotsFinite; exact inferInstance,
      fun i => a.site i.2, fun i => a.Leg i.2, fun i => a.legFinite i.2,
      copyCode a.code n, by
        intro p x y
        rw [Agree]
        exact ⟨fun h i => (a.agree _ _ _).mp (h i.1) i.2,
          fun h i => (a.agree _ _ _).mpr (fun j => h (i,j))⟩⟩

end ATG.A.Network
