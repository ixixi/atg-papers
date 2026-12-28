module

public import ATG.E.Contraction

/-! Exact transformations by the two label maps. -/

@[expose] public section

namespace ATG.Projective
open Matrix Finset

variable {K V V' : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup V'] [Module K V']
variable {X X' Y Y' Z L : Type} [Fintype X] [Fintype X'] [Fintype Y] [Fintype Y'] [Fintype Z]

/-- Exact realization on the two label legs, with no freedom on the vector entries. -/
def Moves (K : Type*) [Field K] [Module K V] (v : X → V) (w : Y → V) : Prop :=
  open Classical in ∃ A B : Matrix Y X K, ∀ a b, (image v A B) a b = if a = b then w a else 0

variable {v : X → V} {w : Y → V} {u : Z → V}

omit [Fintype Z] in
theorem Moves.compose (h : Moves K v w) (h' : Moves K w u) : Moves K v u := by
  classical
  obtain ⟨A,B,hAB⟩ := h
  obtain ⟨C,D,hCD⟩ := h'
  refine ⟨C * A,D * B,fun a b => ?_⟩
  calc
    _ = ∑ z, ∑ y, (C a y * D b z) • image v A B y z := by
      simp only [image, Matrix.of_apply, Matrix.mul_apply, Finset.sum_mul,
        Finset.mul_sum, Finset.sum_smul, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun x _ => ?_
      congr 1
      ac_rfl
    _ = image w C D a b := by
      simp only [hAB]
      simp [image, smul_ite]
    _ = _ := hCD a b

omit [Fintype Y] in
theorem Moves.map (h : Moves K v w) (f : V →ₗ[K] V') : Moves K (f ∘ v) (f ∘ w) := by
  classical
  obtain ⟨A,B,h⟩ := h
  refine ⟨A,B,fun a b => ?_⟩
  simpa [image,apply_ite f] using congrArg f (h a b)

omit [Fintype Y] [Fintype Y'] in
theorem Moves.parallel {v' : X' → V} {w' : Y' → V}
    (h : Moves K v w) (h' : Moves K v' w') :
    Moves K (Sum.elim v v') (Sum.elim w w') := by
  classical
  obtain ⟨A,B,h⟩ := h
  obtain ⟨C,D,h'⟩ := h'
  refine ⟨fromBlocks A 0 0 C,fromBlocks B 0 0 D,fun a b => ?_⟩
  cases a <;> cases b
  · simpa [image, Fintype.sum_sum_type] using h _ _
  · simp [image, Fintype.sum_sum_type]
  · simp [image, Fintype.sum_sum_type]
  · simpa [image, Fintype.sum_sum_type] using h' _ _

omit [Fintype Y] in
theorem moves_relabel (e : Y ≃ X) (c : Y → K) (h : ∀ y, w y = c y • v (e y)) :
    Moves K v w := by
  classical
  refine ⟨of fun a x => if e a = x then c a else 0,
    of fun a x => if e a = x then 1 else 0, fun a b => ?_⟩
  by_cases hab : a = b
  · subst b
    simp [image, h, ite_smul]
  · simp [image, hab, ite_smul]

theorem moves_same (v : X → V) : Moves K v v :=
  moves_relabel (Equiv.refl X) (fun _ => 1) (fun _ => (one_smul ..).symm)

omit [Fintype Y] in
theorem Moves.split {I : Type} [Fintype I] [DecidableEq Y] {v : I → X → V}
    (h : Moves K (fun p : I × X => v p.1 p.2) w) :
    ∃ A B : I → Matrix Y X K, diagonal w = ∑ i, image (v i) (A i) (B i) := by
  obtain ⟨A,B,h⟩ := h
  refine ⟨fun i => of fun y x => A y (i,x), fun i => of fun y x => B y (i,x), ?_⟩
  ext a b
  by_cases he : a = b <;> simpa [he,image,Fintype.sum_prod_type,diagonal_apply] using (h a b).symm

variable [DecidableEq L]

def census (f : X → L) : L → ℕ := fun a => ∑ x, if f x = a then 1 else 0

theorem census_sum (f : X → L) (g : X' → L) :
    census (Sum.elim f g) = census f + census g := by
  funext a
  simp only [census, Fintype.sum_sum_type]; rfl

/-- Independent label sets of the same multiplicities are interchangeable. -/
theorem moves_census {f : X → L} {g : Y → L} (h : census f = census g) (d : L → V) :
    Moves K (d ∘ f) (d ∘ g) := by
  have he (a : L) : Fintype.card {y // g y = a} = Fintype.card {x // f x = a} := by
    simpa only [census, Fintype.card_subtype, Finset.card_filter] using congrFun h.symm a
  let e := fun a => Fintype.equivOfCardEq (he a)
  apply moves_relabel (Equiv.ofFiberEquiv e) (fun _ => (1 : K))
  intro y
  simp only [Function.comp_apply, one_smul, Equiv.ofFiberEquiv_map]

/-- An operation on multiplicities, witnessed by actual finite label matrices. -/
def Realizes (K : Type*) [Field K] [Module K V] (d : L → V) (s t : L → ℕ) : Prop :=
  ∃ (X Y : Type) (_ : Fintype X) (_ : Fintype Y) (f : X → L) (g : Y → L),
    census f = s ∧ census g = t ∧ Moves K (d ∘ f) (d ∘ g)

variable {d : L → V} {s t r s' t' : L → ℕ}

theorem Realizes.of_moves (f : X → L) (g : Y → L) (h : Moves K (d ∘ f) (d ∘ g)) :
    Realizes K d (census f) (census g) := ⟨X,Y,_,_,f,g,rfl,rfl,h⟩

theorem Realizes.on_labels (h : Realizes K d s t) {f : X → L} {g : Y → L}
    (hf : census f = s) (hg : census g = t) : Moves K (d ∘ f) (d ∘ g) := by
  obtain ⟨_,_,_,_,_,_,ha,hb,h⟩ := h
  exact ((moves_census (hf.trans ha.symm) d).compose h).compose
    (moves_census (hb.trans hg.symm) d)

theorem Realizes.compose (h : Realizes K d s t) (h' : Realizes K d t r) :
    Realizes K d s r := by
  obtain ⟨X,Y,_,_,f,g,ha,hb,h⟩ := h
  obtain ⟨Y',Z,_,_,g',f',hc,hd,h'⟩ := h'
  exact ⟨X,Z,_,_,f,f',ha,hd,(h.compose (moves_census (hb.trans hc.symm) d)).compose h'⟩

theorem Realizes.parallel (h : Realizes K d s t) (h' : Realizes K d s' t') :
    Realizes K d (s+s') (t+t') := by
  obtain ⟨X,Y,_,_,f,g,ha,hb,h⟩ := h
  obtain ⟨X',Y',_,_,f',g',hc,hd,h'⟩ := h'
  refine ⟨X ⊕ X',Y ⊕ Y',_,_,Sum.elim f f',Sum.elim g g',
    by rw [census_sum,ha,hc],by rw [census_sum,hb,hd],?_⟩
  have he {α β : Type} (p : α → L) (q : β → L) :
      d ∘ Sum.elim p q = Sum.elim (d ∘ p) (d ∘ q) := by
    funext a
    cases a <;> rfl
  rw [he, he]
  exact h.parallel h'

theorem realizes_empty : Realizes K d 0 0 := by
  let f : Empty → L := Empty.elim
  have hc : census f = 0 := by ext; simp [census]
  exact ⟨Empty,Empty,inferInstance,inferInstance,f,f,hc,hc,moves_same _⟩

end ATG.Projective
