module

public import ATG.Graphs.Rotation

/-! Isolating every actual pair of a label and a receiver's coordinate.
A collision is counted by overwriting just one colour. -/

@[expose] public section
noncomputable section
namespace ATG.Graphs

open Finset
open scoped Classical

variable {W J K : Type} [Fintype W] [Fintype J] {R n : ℕ}

abbrev Paint (W : Type) (R : ℕ) := W → Fin (2*R)

def Isolates (s : Finset W) (w : W) (c : Paint W R) : Prop :=
  ∀ v ∈ s, c v = c w → v = w

theorem collision_bound (hR : 0 < R) (s : Finset W) (hs : s.card ≤ R) (w : W) :
    2 * Fintype.card {c : Paint W R // ¬ Isolates s w c} ≤ Fintype.card (Paint W R) := by
  let Bad := {c : Paint W R // ¬ Isolates s w c}
  have hb (c : Bad) : ∃ v : s, (v:W) ≠ w ∧ c.val v = c.val w := by
    have h := c.property
    unfold Isolates at h
    push Not at h
    obtain ⟨v,hv,hc,hn⟩ := h
    exact ⟨⟨v,hv⟩,hn,hc⟩
  choose v hv he using hb
  let code : Bad × Fin (2*R) → Paint W R × s :=
    fun p => (Function.update p.1.val w p.2, v p.1)
  have hi : Function.Injective code := by
    rintro ⟨a,i⟩ ⟨b,j⟩ h
    obtain ⟨hh,hv'⟩ := Prod.mk.inj h
    have eq (x : W) (hx : x ≠ w) : a.val x = b.val x := by
      simpa [Function.update_of_ne hx] using congrFun hh x
    have eqw : a.val w = b.val w := by
      rw [← he a, ← he b, eq _ (hv a), hv']
    exact Prod.ext (Subtype.ext (funext fun x => by
      by_cases hx : x = w
      · rw [hx,eqw]
      exact eq x hx)) (by simpa using congrFun hh w)
  have h := Fintype.card_le_of_injective code hi
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe] at h
  apply Nat.le_of_mul_le_mul_right _ hR
  rw [mul_assoc, mul_left_comm]
  exact h.trans (Nat.mul_le_mul_left _ hs)

theorem separating_rounds (hR : 0 < R) (hn : Fintype.card J < 2^n)
    (l : J → W) (s : J → Finset W) (hs : ∀ j, (s j).card ≤ R) :
    ∃ c : Fin n → Paint W R, ∃ t : J → Fin n,
      (∀ j, Isolates (s j) (l j) (c (t j))) ∧
      ∀ j a, Isolates (s j) (l j) (c a) → t j ≤ a := by
  have : NeZero (2*R) := ⟨by positivity⟩
  let B (j : J) := {c : Paint W R // ¬ Isolates (s j) (l j) c}
  let U := Fin n → Paint W R
  have hex : ∃ c : U, ∀ j, ∃ a, Isolates (s j) (l j) (c a) := by
    by_contra! h
    choose fail hf using h
    let code : U → Σ j, Fin n → B j :=
      fun c => ⟨fail c, fun a => ⟨c a,hf c a⟩⟩
    let read : (Σ j, Fin n → B j) → U := fun p a => (p.2 a).val
    have hi : Function.Injective code := (show Function.LeftInverse read code from fun _ => rfl).injective
    have hcard := Fintype.card_le_of_injective code hi
    rw [Fintype.card_sigma] at hcard
    have hp : 0 < Fintype.card U := Fintype.card_pos
    apply lt_irrefl (2^n * Fintype.card U)
    calc
      _ ≤ 2^n * (∑ j, Fintype.card (Fin n → B j)) := Nat.mul_le_mul_left _ hcard
      _ ≤ ∑ _j : J, Fintype.card U := by
        rw [mul_sum]
        apply sum_le_sum
        intro j _
        rw [Fintype.card_pi_const, ← mul_pow]
        unfold U
        rw [Fintype.card_pi_const]
        exact Nat.pow_le_pow_left (collision_bound hR _ (hs j) (l j)) _
      _ = Fintype.card J * Fintype.card U := by simp
      _ < _ := Nat.mul_lt_mul_of_pos_right hn hp
  obtain ⟨c,hc⟩ := hex
  let good (j : J) := univ.filter fun a => Isolates (s j) (l j) (c a)
  have hg (j : J) : (good j).Nonempty := by
    obtain ⟨a,ha⟩ := hc j
    exact ⟨a,mem_filter.mpr ⟨mem_univ _,ha⟩⟩
  exact ⟨c,fun j => (good j).min' (hg j),
    fun j => (mem_filter.mp (min'_mem (good j) (hg j))).2,
    fun j a h => min'_le _ _ (mem_filter.mpr ⟨mem_univ a,h⟩)⟩

end ATG.Graphs
