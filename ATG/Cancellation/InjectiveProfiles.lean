module

public import ATG.Cancellation.Triangular
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Removing label collisions from all tuple tests. -/

@[expose] public section
noncomputable section
namespace ATG.Cancellation

open Finset Function
open scoped Classical

variable {I : Type} [Fintype I]

theorem sum_collapse (f : (I → I) → ℕ) {i j : I} (h : i ≠ j) :
    (∑ a : I → I, f (a ∘ update id i j)) =
      Fintype.card I * ∑ a : I → I, if a i = a j then f a else 0 := by
  let swap (p : (I → I) × I) := (update p.1 i p.2, p.1 i)
  have hs : Involutive swap := by
    rintro ⟨a,t⟩
    simp [swap]
  let g (p : (I → I) × I) := if p.1 i = p.1 j then f p.1 else 0
  have hsum := Equiv.sum_comp (Involutive.toPerm swap hs) g
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at hsum
  have he (a : I → I) : (∑ t : I, g (swap (a,t))) = f (a ∘ update id i j) := by
    have hr : update a i (a j) = a ∘ update id i j := by
      ext b
      by_cases hb : b = i
      · simp [hb]
      · simp [update_of_ne hb]
    simp [g,swap,update_of_ne h.symm,hr]
  change (∑ a, ∑ t, g (swap (a,t))) = _ at hsum
  simp_rw [he] at hsum
  simpa only [g, sum_const, card_univ, Nat.nsmul_eq_mul, ← Finset.mul_sum] using hsum

def respectsPairs (s : Finset (I × I)) (a : I → I) : Prop :=
  ∀ p ∈ s, a p.1 ≠ a p.2

theorem sum_avoiding (s : Finset (I × I)) (f g : (I → I) → ℕ)
    (h : ∀ r : I → I, (∑ a, f (a ∘ r)) = ∑ a, g (a ∘ r)) :
    (∑ a, if respectsPairs s a then f a else 0) =
      ∑ a, if respectsPairs s a then g a else 0 := by
  induction hn : s.card using Nat.strong_induction_on generalizing s f g with
  | _ n ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨⟨i,j⟩,hp⟩ := hs
      let t := s.erase (i,j)
      have ht : t ⊂ s := erase_ssubset hp
      have he (a : I → I) : respectsPairs s a ↔ respectsPairs t a ∧ a i ≠ a j := by
        rw [show s = insert (i,j) t from (insert_erase hp).symm]
        simp [respectsPairs, and_comm]
      by_cases hij : i = j
      · simp [he,hij]
      let r : I → I := update id i j
      let u := t.image (Prod.map r r)
      have hu : u.card < s.card := lt_of_le_of_lt card_image_le (card_lt_card ht)
      have hv (a : I → I) : respectsPairs u a ↔ respectsPairs t (a ∘ r) := by
        simp [respectsPairs,u]
      have h1 := ih t.card (hn ▸ card_lt_card ht) t f g h rfl
      have h2 := ih u.card (hn ▸ hu) u (fun a => f (a ∘ r)) (fun a => g (a ∘ r)) (fun q => h (q ∘ r)) rfl
      simp_rw [hv] at h2
      let F (w : (I → I) → ℕ) (a : I → I) := if respectsPairs t a then w a else 0
      have h3 := (sum_collapse (F f) hij).symm.trans (h2.trans (sum_collapse (F g) hij))
      have h4 := Nat.eq_of_mul_eq_mul_left (@Fintype.card_pos I _ ⟨i⟩) h3
      have eq (w : (I → I) → ℕ) :
          (∑ a, if respectsPairs s a then w a else 0) +
          (∑ a, if a i = a j then F w a else 0) = ∑ a, F w a := by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun a _ => by by_cases ha : a i = a j <;> simp [he,ha,F]
      apply Nat.add_right_cancel
      exact (eq f).trans (h1.trans ((eq g).symm.trans (by rw [h4])))
    · simpa [not_nonempty_iff_eq_empty.mp hs, respectsPairs] using h id

/-- The distribution of profiles on all self-maps determines the profiles on
permutations, provided equality of profiles is stable under precomposition. -/
theorem permutation_profile {P : Type} (x y : (I → I) → P)
    (h : ∀ z, (univ.filter fun a => x a = z).card = (univ.filter fun a => y a = z).card)
    (hr : ∀ a b r, x a = y b → x (a ∘ r) = y (b ∘ r)) :
    ∃ σ : Equiv.Perm I, x σ = y id := by
  let F (z : (I → I) → P) (a : I → I) : ℕ := if z a = y id then 1 else 0
  let S := univ.image x ∪ univ.image y
  have total (z : (I → I) → P) (hz : ∀ a, z a ∈ S) (r : I → I) :
      (∑ p ∈ S, ∑ a ∈ univ.filter (fun a => z a = p), F z (a ∘ r)) =
        ∑ a, F z (a ∘ r) :=
    sum_fiberwise_of_maps_to (fun a _ => hz a) _
  have hsum (r : I → I) : (∑ a, F x (a ∘ r)) = ∑ a, F y (a ∘ r) := by
    rw [← total x (fun a => mem_union_left _ (mem_image_of_mem _ (mem_univ a))),
      ← total y (fun a => mem_union_right _ (mem_image_of_mem _ (mem_univ a)))]
    refine sum_congr rfl fun p _ => ?_
    let e := Fintype.equivOfCardEq (by simpa only [Fintype.card_coe] using h p :
      Fintype.card ↥(univ.filter fun a => x a = p) = Fintype.card ↥(univ.filter fun a => y a = p))
    rw [← sum_attach, ← sum_attach (univ.filter fun a => y a = p)]
    refine Fintype.sum_equiv e _ _ fun a => ?_
    have he := hr _ _ r ((mem_filter.mp a.property).2.trans (mem_filter.mp (e a).property).2.symm)
    simp only [F, he]
  let t := univ.filter (fun p : I × I => p.1 ≠ p.2)
  have hpos : 0 < ∑ a, if respectsPairs t a then F y a else 0 := by
    apply Nat.lt_of_lt_of_le _ (single_le_sum (f := fun a => if respectsPairs t a then F y a else 0)
      (fun _ _ => Nat.zero_le _) (mem_univ id))
    simp [F, respectsPairs, t]
  rw [← sum_avoiding t (F x) (F y) hsum] at hpos
  obtain ⟨a,_,ha⟩ := exists_ne_zero_of_sum_ne_zero hpos.ne'
  have hinj : Injective a := by
    intro i j hij
    by_contra hne
    have ht : respectsPairs t a := by by_contra h'; simp [h'] at ha
    exact ht (i,j) (by simp [t,hne]) hij
  have he : x a = y id := by by_contra h'; simp [F,h'] at ha
  exact ⟨Equiv.ofBijective a ((Fintype.bijective_iff_injective_and_card a).mpr ⟨hinj,rfl⟩), he⟩

end ATG.Cancellation
