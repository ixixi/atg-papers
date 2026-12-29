module

public import ATG.Graphs.RankOne

/-! Equality for each finite joint law on its positive cells, and sharpness after the common part has been removed. -/

@[expose] public section
noncomputable section
namespace ATG.Graphs

open ATG.A ATG.Types Filter Topology Real Finset Equiv
open scoped Classical

attribute [local instance] componentFinite
open ATG.B

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J] {p : A → ℝ}
  {x : A → I} {y : A → J} {f : Evaluation}

theorem law_strict (hp : p ∈ laws A) (h : ∀ a, 0 < p a) (hc : ¬ComponentProduct x y p) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ f : Evaluation, System f → ε < gain (middle f) x y p := by
  have ho : Obstruction (marginal (pair x y) p) := by
    by_contra hn
    exact hc (rank_one hp h hn)
  obtain ⟨ε,hε,he⟩ := law_separation (marginal_mem _ hp) ho
  refine ⟨ε,hε,fun f hf => ?_⟩
  have ht := he f hf
  rw [gain_push hf.2.1.1 hf.2.1.2 Prod.fst Prod.snd _ hp] at ht
  exact ht

theorem individual_equality (hf : System f) (hp : p ∈ laws A) (h : ∀ a, 0 < p a)
    (x : A → I) (y : A → J) :
    (gain (middle f) x y p = 0 ↔ ComponentProduct x y p) ∧
    (gain (middle f) x y p = 0 ↔ information x y p = entropy (marginal (component x y) p)) := by
  obtain ⟨_,hi,hg⟩ := residual_bound hf.2 hp h x y
  have h₁ : gain (middle f) x y p = 0 → ComponentProduct x y p := by
    intro he
    by_contra hn
    obtain ⟨ε,hε,hg⟩ := law_strict hp h hn
    linarith only [hg f hf,hε,he]
  have h₂ : ComponentProduct x y p → information x y p = entropy (marginal (component x y) p) := by
    intro hc
    apply sub_eq_zero.mp
    rw [hi]
    apply sum_eq_zero
    intro w _
    rw [information_factor (branch_law hp _ w (component_mass hp h x y w)) (hc w),mul_zero]
  have h₃ : information x y p = entropy (marginal (component x y) p) → gain (middle f) x y p = 0 :=
    fun he => le_antisymm (by simpa only [he,sub_self,mul_zero] using hg)
      (gain_nonneg hf.2 x y hp)
  exact ⟨⟨h₁,h₃ ∘ h₂⟩,⟨h₂ ∘ h₁,h₃⟩⟩

theorem path_common (q : Fin 3 → ℝ) (hq : q ∈ laws (Fin 3)) :
    entropy (marginal (component leftBit rightBit) q) = 0 := by
  have hc (i : Fin 3) : component leftBit rightBit i = component leftBit rightBit 0 := by
    fin_cases i
    · rfl
    · exact same_component (Or.inr bits_path.1)
    exact same_component (Or.inl bits_path.2.1)
  rw [entropy_observe]
  have ht (i) : marginal (component leftBit rightBit) q (component leftBit rightBit i) = 1 := by
    simp only [marginal,hc,ite_true,hq.2]
  simp [ht]

theorem residual_sharp (hf : Both f) {b : ℝ}
    (hb : ∀ q ∈ laws (Fin 3), (∀ a, 0 < q a) →
       gain f leftBit rightBit q ≤ b *
        (information leftBit rightBit q - entropy (marginal (component leftBit rightBit) q))) :
    alpha f ≤ b := by
  apply best_lower hf
  intro u v hu hv huv hi
  let q : Fin 3 → ℝ := ![1-u-v,u,v]
  have ht (a) : 0 < q a := by fin_cases a <;> simp [q] <;> linarith
  have hq : q ∈ laws (Fin 3) := ⟨fun a => (ht a).le,by simp [q,Fin.sum_univ_three]; ring⟩
  have he : marginal (pair leftBit rightBit) q = three u v := bits_three hq
  rw [div_le_iff₀ hi,threeGain,threeInfo,← he,information_push,gain_push hf.1.1 hf.1.2 _ _ _ hq]
  have hh := hb q hq ht
  rw [path_common q hq,sub_zero] at hh
  exact hh

end ATG.Graphs
