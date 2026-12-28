module

public import ATG.E.Scheduling

/-! A stationary dual and finite attainment without a reachability hypothesis. -/

@[expose] public section

namespace ATG.Projective
open Finset
noncomputable section

variable {X : Type}

def Bundle (M : Stock X → Stock X → Prop) (a b : Stock X) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (u v : J → Stock X),
    (∀ j, M (u j) (v j)) ∧ (∑ j, u j) = a ∧ (∑ j, v j) = b

variable {M : Stock X → Stock X → Prop} {a b c d : Stock X}

theorem bundle_zero (M : Stock X → Stock X → Prop) : Bundle M 0 0 :=
  ⟨Empty,inferInstance,Empty.elim,Empty.elim,fun i => i.elim, by simp,by simp⟩

theorem bundle_one (h : M a b) : Bundle M a b :=
  ⟨Unit,inferInstance,fun _ => a,fun _ => b,fun _ => h,by simp,by simp⟩

theorem bundle_add (ha : Bundle M a b) (hb : Bundle M c d) : Bundle M (a+c) (b+d) := by
  obtain ⟨J,_,u,v,h,rfl,rfl⟩ := ha
  obtain ⟨J',_,u',v',h',rfl,rfl⟩ := hb
  exact ⟨J ⊕ J',inferInstance,Sum.elim u u',Sum.elim v v',by
    rintro (j|j)
    · exact h j
    · exact h' j,by simp [Fintype.sum_sum_type],by simp [Fintype.sum_sum_type]⟩

theorem integral_balance [Fintype X] (G : Finset (Stock X × Stock X))
    (hm : Supports G 1) (s t : Stock X) (ht : t ≠ 0) :
    ∃ (w a b : Stock X) (q p : ℕ), Supports G w ∧ 0 < w ⬝ᵥ t ∧
      0 < q ∧ p * (w ⬝ᵥ t) = q * (w ⬝ᵥ s) ∧
      Bundle (fun x y => (x,y) ∈ G) a b ∧ p • t + a ≤ q • s + b :=
  balance_price G (bundle_zero _) bundle_add (fun _ h => bundle_one h) hm s t ht

variable [DecidableEq X] {L : Type} [Fintype L] [DecidableEq L]

theorem scatter_sum (e : L → X) (J : Finset L) :
    scatter e (unitList J) = ∑ j ∈ J, Pi.single (e j) 1 := by
  funext x
  simp only [scatter,unitList,Finset.sum_apply,Pi.single_apply]
  have he : univ.filter (fun j => j ∈ J) = J := by ext; simp
  conv_rhs => rw [← he,sum_filter]
  exact sum_congr rfl fun i _ => by split_ifs <;> grind

theorem scatter_erase (e : L → X) {J : Finset L} (x : X) (h : 0 < scatter e (unitList J) x) :
    ∃ J' : Finset L, J'.card+1 = J.card ∧
      scatter e (unitList J) - Pi.single x 1 = scatter e (unitList J') := by
  have he : ∃ i ∈ J, x = e i := by
    by_contra! he
    have hz : scatter e (unitList J) x = 0 := by
      rw [scatter_sum,Finset.sum_apply]
      exact sum_eq_zero fun i hi => by simp [he i hi]
    omega
  obtain ⟨i,hi,rfl⟩ := he
  refine ⟨J.erase i, by rw [card_erase_of_mem hi]; have := card_pos.mpr ⟨i,hi⟩; omega,?_⟩
  rw [scatter_sum,scatter_sum,← sum_erase_add J _ hi]
  funext y
  exact Nat.add_sub_cancel _ _

variable {K F : Type*} [Field K] [Field F] [LinearOrder F] [IsStrictOrderedRing F]
variable {I : Type} {A : I → Type} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
variable {D : ∀ i, A i → Plane K} {E : ∀ i, A i → X}

def UnitLoss (E : ∀ i, A i → X) (u v : Stock X) : Prop :=
  ∃ (i : I) (J O : Finset (A i)), J.card = O.card+1 ∧
    u = scatter (E i) (unitList J) ∧ v = scatter (E i) (unitList O)

theorem unit_shorten (E : ∀ i, A i → X) : CanShorten (UnitLoss E) := by
  rintro u v ⟨i,J,O,hj,rfl,rfl⟩ x y hx hy
  obtain ⟨J',hj',he⟩ := scatter_erase _ _ hx
  obtain ⟨O',ho',he'⟩ := scatter_erase _ _ hy
  exact ⟨i,J',O',by omega,he,he'⟩

theorem unit_runs (hd : Directions D) (h : UnitLoss E a b) : Simultaneous E D a b := by
  obtain ⟨i,J,O,hc,rfl,rfl⟩ := h
  exact .line i (interpolate_move (hd.2 i) hc)

variable [Fintype X]

theorem unit_loss (h : UnitLoss E a b) : (∑ x, a x) = (∑ x, b x) + 1 := by
  have he (i : I) (J : Finset (A i)) : (∑ x, scatter (E i) (unitList J) x) = J.card := by
    simp only [scatter]
    rw [sum_comm]
    simp [unitList]
  obtain ⟨i,J,O,hc,rfl,rfl⟩ := h
  rw [he,he,hc]

theorem bundle_runs (hd : Directions D) (ha : Bundle (UnitLoss E) a b)
    (h : d + a ≤ c + b) : ∃ n : ℕ, Exec (Simultaneous E D) n c d ∧
      (∑ x, d x) + n ≤ ∑ x, c x := by
  obtain ⟨J,_,u,v,hr,rfl,rfl⟩ := ha
  exact ⟨_,schedule (parallel_lines E D) (unit_shorten E) (unit_runs hd)
    (fun j _ => hr j) h,move_count (fun j _ => unit_loss (hr j)) h⟩

theorem stationary_upper (hd : Directions D) {U : X → F} (hu : 0 ≤ U)
    (hw : Adjacent E U U) {h p q : ℕ}
    (he : Exec (Simultaneous E D) h (q • a) (p • b)) : p * mass U b ≤ q * mass U a :=
  price_upper hd he (W := fun _ => U) ⟨fun _ => hu,fun _ => hw⟩

variable [Fintype I]

theorem stationary_dual (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (hd : Directions D) (E : ∀ i, A i → X)
    (s t : Stock X) (ht : t ≠ 0) :
    ∃ (w : Stock X) (q p h : ℕ), 0 < q ∧ 0 < w ⬝ᵥ t ∧
      Adjacent E (fun x => (w x : R)) (fun x => (w x : R)) ∧
      p * (w ⬝ᵥ t) = q * (w ⬝ᵥ s) ∧
      Exec (Simultaneous E D) h (q • s) (p • t) ∧
      p * (∑ x, t x) + h ≤ q * (∑ x, s x) ∧
      ∀ k a b : ℕ, Exec (Simultaneous E D) k (a • s) (b • t) → b*q ≤ a*p := by
  classical
  let G := univ.biUnion fun i => movesAt (E i)
  have hg : ∀ m ∈ G, Bundle (UnitLoss E) m.1 m.2 := by
    intro m hm
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hm
    obtain ⟨⟨J,O⟩,h,rfl⟩ := mem_image.mp hi
    exact bundle_one ⟨i,J,O,(mem_filter.mp h).2,rfl,rfl⟩
  have hl : Supports G 1 := fun m hm => moves_mass hd E m (mem_union_right _ hm)
  obtain ⟨w,u,v,q,p,hw,hwt,hq,he,ha,hb⟩ := balance_price G
    (bundle_zero _) bundle_add hg hl s t ht
  obtain ⟨h,hr,hm⟩ := bundle_runs hd ha hb
  have hW : CoversPrice (finiteMoves E) w w := by
    intro m hmem
    rcases mem_union.mp hmem with hi|hi
    · obtain ⟨_,_,rfl⟩ := mem_image.mp hi
      exact le_rfl
    · exact hw m hi
  have hy := prices_adjacent ℚ hW
  refine ⟨w,q,p,h,hq,hwt,prices_adjacent R hW,he,hr,?_,fun k a b e => ?_⟩
  · simpa only [Pi.smul_apply,smul_eq_mul,← mul_sum] using hm
  · have hz := stationary_upper hd (fun _ => Nat.cast_nonneg _) hy e
    rw [mass_cast,mass_cast] at hz
    have h' : b * (w ⬝ᵥ t) ≤ a * (w ⬝ᵥ s) := by exact_mod_cast hz
    apply Nat.le_of_mul_le_mul_right _ hwt
    rw [mul_assoc a p,he]
    convert Nat.mul_le_mul_left q h' using 1 <;> ring

end
end ATG.Projective
