module

public import ATG.Graphs.Regular

/-! Strict collision counts and exact sizes of the translation sets. -/

@[expose] public section
noncomputable section
namespace ATG.Graphs

open ATG.A ATG.Types Filter Topology Real Finset Equiv
open scoped Classical

variable {W G D I : Type} [Fintype W] [Group G] [Fintype G] [Fintype D] [Fintype I]

theorem strict_collision {R : ℕ} (hR : 0 < R) (s : Finset W) (hs : s.card ≤ R) (w : W)
    (hw : w ∈ s) :
    Fintype.card {c : Paint W R // ¬ Isolates s w c} * (2*R) ≤
      Fintype.card (Paint W R) * (R-1) ∧
    2 * Fintype.card {c : Paint W R // ¬ Isolates s w c} < Fintype.card (Paint W R) := by
  let Bad := {c : Paint W R // ¬ Isolates s w c}
  have hb (c : Bad) : ∃ v : s.erase w, c.val v = c.val w := by
    have h := c.property
    unfold Isolates at h
    push Not at h
    obtain ⟨v,hv,hc,hn⟩ := h
    exact ⟨⟨v,mem_erase.mpr ⟨hn,hv⟩⟩,hc⟩
  choose v he using hb
  let code : Bad × Fin (2*R) → Paint W R × ↥(s.erase w) :=
    fun p => (Function.update p.1.val w p.2, v p.1)
  have hi : Function.Injective code := by
    rintro ⟨a,i⟩ ⟨b,j⟩ h
    obtain ⟨hh,hv⟩ := Prod.mk.inj h
    have eq (x : W) (hx : x ≠ w) : a.val x = b.val x := by
      simpa [Function.update_of_ne hx] using congrFun hh x
    have eqw : a.val w = b.val w := by
      rw [← he a, ← he b, eq _ (mem_erase.mp (v a).property).1, hv]
    exact Prod.ext (Subtype.ext (funext fun x => by
      by_cases hx : x = w
      · rw [hx,eqw]
      exact eq x hx)) (by simpa using congrFun hh w)
  have h := Fintype.card_le_of_injective code hi
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,
    card_erase_of_mem hw] at h
  have ht := h.trans (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right hs 1))
  have : NeZero (2*R) := ⟨by positivity⟩
  have hp := Fintype.card_pos (α:=Paint W R)
  refine ⟨ht,?_⟩
  apply lt_of_mul_lt_mul_right _ (Nat.zero_le R)
  rw [mul_assoc,mul_left_comm]
  exact ht.trans_lt (Nat.mul_lt_mul_of_pos_left (by omega) hp)

variable {l : G → I}

theorem fibre_size (hl : Homogeneous l) (a : G) :
    volume l * tally l (l a) = Fintype.card G := by
  calc
    _ = ∑ _i ∈ univ.image l, tally l (l a) := by simp [volume]
    _ = ∑ i ∈ univ.image l, tally l i := by
        apply sum_congr rfl
        intro i hi
        obtain ⟨b,_,rfl⟩ := mem_image.mp hi
        exact hl.tally_eq a b
    _ = ∑ i, tally l i := by
        apply sum_subset (subset_univ _)
        exact fun i _ hi => tally_absent l i (fun b he => hi (mem_image.mpr ⟨b,mem_univ _,he⟩))
    _ = _ := tally_sum l

theorem fraction_exact (hl : Homogeneous l) (p : D → G) :
    (univ.filter fun g => ∃ d, l g = l (p d)).card * volume l =
      Fintype.card G * volume (l ∘ p) := by
  let S := univ.image (l ∘ p)
  have he (g : G) : (∃ d, l g = l (p d)) ↔ l g ∈ S := by
    simp [S,eq_comm]
  simp_rw [he]
  have hc : (univ.filter fun g => l g ∈ S).card = ∑ i ∈ S, tally l i := by
    have hf (i : I) : tally l i = ∑ g, (if l g=i then 1 else 0 : ℕ) := by
      simp [tally,Fintype.card_subtype]
    simp_rw [hf]
    rw [sum_comm]
    simp
  rw [hc,sum_mul]
  have ht (i) (hi : i ∈ S) : tally l i * volume l = Fintype.card G := by
    obtain ⟨d,_,rfl⟩ := mem_image.mp hi
    rw [mul_comm]
    exact fibre_size hl (p d)
  rw [sum_congr rfl ht,sum_const,nsmul_eq_mul,mul_comm]
  rfl

theorem translates_exact (hl : Homogeneous l) (p : D → G) (a : G) :
    (translates l p (l a)).card * volume l = Fintype.card G * volume (l ∘ p) := by
  have h (g : G) : (∃ d, l (g*p d) = l a) ↔ ∃ d, l (g⁻¹*a) = l (p d) := by
    constructor
    · rintro ⟨d,hd⟩
      exact ⟨d,by simpa using hl g⁻¹ _ _ hd.symm⟩
    rintro ⟨d,hd⟩
    exact ⟨d,by simpa using hl g _ _ hd.symm⟩
  let e := (Equiv.inv G).trans (Equiv.mulRight a)
  have hh : (translates l p (l a)).card = (univ.filter fun g => ∃ d, l g = l (p d)).card := by
    rw [translates, ← Fintype.card_subtype, ← Fintype.card_subtype]
    exact Fintype.card_congr (subtypeEquiv e h)
  rw [hh,fraction_exact hl]

theorem width_exact [Nonempty D] (hl : Homogeneous l) (p : D → G) :
    width l p * volume l = Fintype.card G * volume (l ∘ p) := by
  have : Nonempty I := ⟨l 1⟩
  obtain ⟨i,_,hi⟩ := exists_mem_eq_sup univ univ_nonempty (fun i => (translates l p i).card)
  apply le_antisymm
  · rw [width,hi]
    exact translates_bound hl p i
  rw [← translates_exact hl p 1]
  exact Nat.mul_le_mul_right _ (le_sup (f:=fun i => (translates l p i).card) (mem_univ _))

end ATG.Graphs
