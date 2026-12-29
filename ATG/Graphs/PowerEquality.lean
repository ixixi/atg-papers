module

public import ATG.Graphs.Powers
public import ATG.Graphs.Dilute

/-! Additivity on a finite number of independent copies in an arbitrary coordinate set. -/

@[expose] public section
noncomputable section
namespace ATG.Graphs

open ATG.A ATG.Types Filter Topology Real Finset Equiv
open scoped Classical

variable {A B I J : Type} [Fintype A] [Fintype B] [Fintype I] [Fintype J]
  {f : Evaluation} {p : A → ℝ}

omit [Fintype B] in
theorem equiv_law (e : A ≃ B) (p : A → ℝ) (q : B → ℝ) (h : ∀ a, q (e a) = p a) :
    marginal e p = q := by
  funext b
  obtain ⟨a,rfl⟩ := e.surjective b
  simp [marginal,e.injective.eq_iff,h]

theorem word_price (hf : Both f) (hp : p ∈ laws A) (x : A → I) (y : A → J) (n : ℕ) :
    typePrice f (observed (Fin n) x) (observed (Fin n) y) (independent (Fin n) p) =
      n * typePrice f x y p := by
  induction n with
  | zero =>
    have h := constant_deficit hf (observed (Fin 0) x) (observed (Fin 0) y)
      (independent_law _ hp) (fun _ _ => Subsingleton.elim _ _)
    rw [deficit,independent_push,independent_push,
      independent_entropy _ (marginal_mem x hp),independent_entropy _ (marginal_mem y hp),
      Fintype.card_fin,Nat.cast_zero] at h
    rw [Nat.cast_zero]
    linarith
  | succ n ih =>
    let e : A × (Fin n → A) ≃ (Fin (n+1) → A) := Fin.consEquiv (fun _ : Fin (n+1) => A)
    have he : marginal e (productLaw p (independent (Fin n) p)) = independent (Fin (n+1)) p := by
      apply equiv_law
      intro a
      simp [independent,e,Fin.prod_univ_succ,productLaw]
    have hh {D : Type} (u : A → D) (a b : A × (Fin n → A)) :
        (observed (Fin (n+1)) u ∘ e) a = (observed (Fin (n+1)) u ∘ e) b ↔
        Prod.map u (observed (Fin n) u) a = Prod.map u (observed (Fin n) u) b := by
      have hv (w : A × (Fin n → A)) :
          (observed (Fin (n+1)) u ∘ e) w =
            Fin.consEquiv (fun _ : Fin (n+1) => D) (Prod.map u (observed (Fin n) u) w) := by
        funext i
        cases i using Fin.cases <;> simp [observed,e]
      rw [hv,hv,Equiv.apply_eq_iff_eq]
    have hq := product_law hp (independent_law (Fin n) hp)
    rw [← he,typePrice_push hf.1.1 hf.1.2 _ _ _ hq,typePrice_congr hf.1.1 hf.1.2 hq (hh x) (hh y),
      typePrice_product hf.1.1 hf.1.2 _ _ _ _ hp (independent_law _ hp),ih,Nat.cast_succ]
    ring

theorem gain_power_eq (hf : Both f) (hp : p ∈ laws A) {x : A → I} {y : A → J}
    (hi : Function.Injective (pair x y)) (T : Type) [Fintype T] [DecidableEq T] :
    gain f (observed T x) (observed T y) (independent T p) =
      Fintype.card T * gain f x y p := by
  let n := Fintype.card T
  let r := Fintype.equivFin T
  let e : (Fin n → A) ≃ (T → A) := Equiv.arrowCongr r.symm (Equiv.refl _)
  have he : marginal e (independent (Fin n) p) = independent T p := by
    apply equiv_law
    intro w
    exact Fintype.prod_equiv r _ _ fun _ => rfl
  have hh {D : Type} (u : A → D) (a b : Fin n → A) :
      (observed T u ∘ e) a = (observed T u ∘ e) b ↔
      observed (Fin n) u a = observed (Fin n) u b := by
    constructor
    · intro h
      funext i
      obtain ⟨t,rfl⟩ := r.surjective i
      exact congrFun h t
    exact fun h => funext fun t => congrFun h (r t)
  have hq := independent_law (Fin n) hp
  rw [gain_score _ _ _ (independent_simple T hi),gain_score _ _ _ hi,independent_score T hp,
    ← he,typePrice_push hf.1.1 hf.1.2 _ _ _ hq,typePrice_congr hf.1.1 hf.1.2 hq (hh x) (hh y),
    word_price hf hp,mul_sub]

end ATG.Graphs
