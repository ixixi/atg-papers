module

public import ATG.E.LineRank

/-! Homogeneous interpolation without a coordinate chart. -/

@[expose] public section

namespace ATG.Projective
open Finset Matrix
noncomputable section

variable {K : Type*} [Field K] {A : Type} [DecidableEq A]
variable {D : A → Plane K} {I O : Finset A}

def pencilBasis (D : A → Plane K) (I : Finset A) (i : A) (v : Plane K) : K :=
  ∏ j ∈ I.erase i, bracket v (D j) / bracket (D i) (D j)

theorem basis_drop (D : A → Plane K) (I : Finset A) {j : A} (hj : j ∈ I)
    (hd : ∀ a b, a ≠ b → bracket (D a) (D b) ≠ 0)
    (v : Plane K) (f : A → K) :
    (∑ i ∈ I, pencilBasis D I i v * (bracket (D i) (D j) * f i)) =
      bracket v (D j) * ∑ i ∈ I.erase j, pencilBasis D (I.erase j) i v * f i := by
  have hz : bracket (D j) (D j) = 0 := by simp [bracket,mul_comm]
  rw [← sum_erase (a := j) I (by rw [hz,zero_mul,mul_zero]),mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have he : (I.erase j).erase i = (I.erase i).erase j := by
    ext; simp [and_left_comm]
  unfold pencilBasis
  rw [he, ← prod_erase_mul _ _ (mem_erase.mpr ⟨(mem_erase.mp hi).1.symm,hj⟩ :
    j ∈ I.erase i)]
  field_simp [hd i j (mem_erase.mp hi).1]

set_option maxHeartbeats 1000000 in
theorem basis_interpolate (hd : ∀ a b, a ≠ b → bracket (D a) (D b) ≠ 0)
    (I O : Finset A) (hc : I.card = O.card + 2) (v : Plane K) (k : Bool) :
    (∑ i ∈ I, pencilBasis D I i v *
      ((∏ j ∈ O, bracket (D i) (D j)) * D i k)) =
        (∏ j ∈ O, bracket v (D j)) * v k := by
  induction O using Finset.induction_on generalizing I with
  | empty =>
    have hi : I.card = 2 := hc
    obtain ⟨a,b,h,rfl⟩ := card_eq_two.mp hi
    have hp := congrFun (resolve_pair (hd a b h) v) k
    simp [pencilBasis, h, show ({a,b} : Finset A).erase b = {a} by ext i; simp; grind, bracket_swap (D a) (D b), bracket_swap v (D a),div_neg,neg_div] at hp ⊢
    exact hp
  | @insert z O hz ih =>
    rw [card_insert_of_notMem hz] at hc
    obtain ⟨a,ha,b,hb,h⟩ := one_lt_card.mp (show 1 < I.card by omega)
    let f := fun i => (∏ j ∈ O, bracket (D i) (D j)) * D i k
    let u := bracket (D a) (D z) / bracket (D a) (D b)
    let w := bracket (D b) (D z) / bracket (D b) (D a)
    have hs (x : Plane K) : bracket x (D z) =
        u * bracket x (D b) + w * bracket x (D a) := by
      unfold u w
      rw [bracket_swap (D a) (D b)]
      field_simp [hd a b h]
      unfold bracket
      ring
    have hm (i : A) : pencilBasis D I i v *
        ((∏ j ∈ insert z O, bracket (D i) (D j)) * D i k) =
        u * (pencilBasis D I i v * (bracket (D i) (D b) * f i)) +
        w * (pencilBasis D I i v * (bracket (D i) (D a) * f i)) := by
      rw [prod_insert hz,hs]
      unfold f
      ring
    simp only [hm, sum_add_distrib, ← mul_sum]
    rw [basis_drop D I hb hd, basis_drop D I ha hd, prod_insert hz, hs]
    unfold f
    rw [ih _ (by rw [card_erase_of_mem hb]; omega),
        ih _ (by rw [card_erase_of_mem ha]; omega)]
    ring

theorem basis_matrices (hd : ∀ a b, a ≠ b → bracket (D a) (D b) ≠ 0)
    (hc : I.card = O.card + 1) {a b : A} (ha : a ∈ O) (hb : b ∈ O) (k : Bool) :
    (∑ i ∈ I, (pencilBasis D I i (D a) * pencilBasis D O b (D i)) * D i k) =
        if a = b then D a k else 0 := by
  let M := ∏ j ∈ O.erase b, bracket (D b) (D j)
  have hm : M ≠ 0 := prod_ne_zero_iff.mpr fun j hj => hd b j (mem_erase.mp hj).1.symm
  calc
    _ = (∑ i ∈ I, pencilBasis D I i (D a) *
      ((∏ j ∈ O.erase b, bracket (D i) (D j)) * D i k)) / M := by
      rw [div_eq_mul_inv, sum_mul]
      refine sum_congr rfl fun i _ => ?_
      rw [show pencilBasis D O b (D i) = (∏ j ∈ O.erase b, bracket (D i) (D j)) / M by simp [pencilBasis,M]]
      ring
    _ = _ := by
      rw [basis_interpolate hd I (O.erase b) (by have := card_pos.mpr ⟨b,hb⟩; rw [card_erase_of_mem hb]; omega)]
      by_cases he : a = b
      · subst a
        rw [ite_eq_left rfl]
        exact mul_div_cancel_left₀ _ hm
      · have he' : (∏ j ∈ O.erase b, bracket (D a) (D j)) = 0 :=
          prod_eq_zero (mem_erase.mpr ⟨he,ha⟩) (by simp [bracket,mul_comm])
        simp [he,he']

def unitList (I : Finset A) (a : A) : ℕ := if a ∈ I then 1 else 0

theorem unitList_census (I : Finset A) : census (fun i : I => i.val) = unitList I := by
  funext a
  unfold census unitList
  rw [← sum_subtype (p := fun i => i ∈ I) I (fun _ => Iff.rfl) (fun i => if i = a then 1 else (0 : ℕ))]
  simp

theorem interpolate_move (hd : ∀ a b, a ≠ b → bracket (D a) (D b) ≠ 0)
    (hc : I.card = O.card + 1) : Realizes K D (unitList I) (unitList O) := by
  refine ⟨I,O,inferInstance,inferInstance,Subtype.val,Subtype.val,unitList_census I,
    unitList_census O, of (fun a i => pencilBasis D I i (D a)),
    of (fun b i => pencilBasis D O b (D i)), fun a b => ?_⟩
  funext k
  have he := basis_matrices hd hc a.property b.property k
  rw [sum_subtype (p := fun i => i ∈ I) I (fun _ => Iff.rfl) (F := inferInstance)] at he
  simpa [image, apply_ite (fun x : Plane K => x k),Subtype.val_inj] using he

end
end ATG.Projective
