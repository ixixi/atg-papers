module

public import ATG.Graphs.Single

/-! Independent acceptance tests at each side of a joint law. -/

@[expose] public section
noncomputable section
namespace ATG.Graphs

open ATG.A ATG.Types Filter Topology Real Finset Equiv
open scoped Classical

variable {A I J K L : Type} [Fintype A] [Fintype I] [Fintype J] [Fintype K] [Fintype L]
  {w : A → ℝ} {f : Evaluation}

theorem accept_left (hf : Both f) (x : A → I) (y : A → J) (hw : ∀ a, 0 ≤ w a)
    {k : I → ℝ} (hk : ∀ i, k i ∈ Set.Icc (0:ℝ) 1) :
    weightedGain f x y (fun a => k (x a) * w a) ≤ weightedGain f x y w := by
  let u := fun b : Bool => if b then k else fun i => 1-k i
  have hu (t i) : 0 ≤ u t i := by
    cases t
    · exact sub_nonneg.mpr (hk i).2
    exact (hk i).1
  have ht := weighted_disclose (k:=u) (d:=fun _ => (1:ℝ)) hf.1.1 hf.1.2 x y hw
    (fun _ => zero_le_one) hu zero_lt_one (by intro i; simp [u])
  simp only [Fintype.sum_bool,one_mul] at ht
  exact le_trans (le_add_of_nonneg_right (weighted_nonneg hf x y (fun a =>
    mul_nonneg (hu false (x a)) (hw a)))) ht

variable {p : I × J → ℝ}

theorem filtered_gain (hf : Both f) (hp : p ∈ laws (I × J)) {u : I → ℝ} {v : J → ℝ}
    (hu : ∀ i, u i ∈ Set.Icc (0:ℝ) 1) (hv : ∀ j, v j ∈ Set.Icc (0:ℝ) 1) :
    weightedGain f Prod.fst Prod.snd (fun z => v z.2 * (u z.1 * p z)) ≤
      gain f Prod.fst Prod.snd p := by
  have h := accept_left (both_reverse hf) Prod.snd Prod.fst
    (w:=fun z => u z.1 * p z) (fun z => mul_nonneg (hu _).1 (hp.1 _)) hv
  rw [weighted_reverse,weighted_reverse] at h
  apply (h.trans (accept_left hf _ _ hp.1 hu)).trans_eq
  have ht : total p = 1 := hp.2
  simp [weightedGain,ht,show normalized p = p by funext z; simp [normalized,ht]]

theorem restrict_gain (hf : Both f) (hp : p ∈ laws (I × J)) {u : K → ℝ} {v : L → ℝ}
    (hu : ∀ i, u i ∈ Set.Icc (0:ℝ) 1) (hv : ∀ j, v j ∈ Set.Icc (0:ℝ) 1)
    {i : K → I} {j : L → J} (hi : Function.Injective i) (hj : Function.Injective j) :
    weightedGain f Prod.fst Prod.snd (fun z : K × L => v z.2 * (u z.1 * p (i z.1,j z.2))) ≤
      gain f Prod.fst Prod.snd p := by
  let a := Function.extend i u (fun _ => 0)
  let b := Function.extend j v (fun _ => 0)
  have ha (d) : a d ∈ Set.Icc (0:ℝ) 1 := by
    by_cases h : ∃ k, i k = d
    · obtain ⟨k,rfl⟩ := h
      simpa [a,hi.extend_apply] using hu k
    simp [a,h]
  have hb (d) : b d ∈ Set.Icc (0:ℝ) 1 := by
    by_cases h : ∃ k, j k = d
    · obtain ⟨k,rfl⟩ := h
      simpa [b,hj.extend_apply] using hv k
    simp [b,h]
  let r := fun z : K × L => v z.2 * (u z.1 * p (i z.1,j z.2))
  have hr (z) : 0 ≤ r z := mul_nonneg (hv _).1 (mul_nonneg (hu _).1 (hp.1 _))
  have he : marginal (pair (i ∘ Prod.fst) (j ∘ Prod.snd)) r =
      fun z => b z.2 * (a z.1 * p z) := by
    funext ⟨s,t⟩
    by_cases hs : ∃ k, i k = s
    · obtain ⟨k,rfl⟩ := hs
      by_cases ht : ∃ l, j l = t
      · obtain ⟨l,rfl⟩ := ht
        rw [marginal,sum_eq_single (k,l)]
        · simp [pair,r,a,b,hi.extend_apply,hj.extend_apply]
        · rintro ⟨k',l'⟩ _ hne
          simp [pair,hi.eq_iff,hj.eq_iff] at *
          exact fun e e' => (hne e e').elim
        simp
      push Not at ht
      simp [pair,marginal,b,ht]
    push Not at hs
    simp [pair,marginal,a,hs]
  have ht := filtered_gain hf hp ha hb
  rw [← he,weighted_push hf _ _ hr] at ht
  refine le_trans (le_of_eq ?_) ht
  change weightedGain f Prod.fst Prod.snd r = _
  rw [weightedGain,weightedGain]
  rcases (total_nonneg hr).eq_or_lt with h|h
  · simp [← h]
  exact congrArg (total r * ·) (gain_congr hf.1.1 hf.1.2 (normalized_law hr h)
    (fun _ _ => hi.eq_iff.symm) (fun _ _ => hj.eq_iff.symm))

end ATG.Graphs
