module

public import ATG.A.ExplicitProbe
public import ATG.A.RationalCollision

/-! All but countably many positions handle all finite profiles at once.
The series gives one such position explicitly, necessarily irrational. -/

@[expose] public section
noncomputable section
namespace ATG.A
open Finset MeasureTheory

def separatesProfiles (s : ℝ) :=
  ∀ (S : Finset ℝ) (c : ℝ → ℤ), S.Nonempty →
    (∀ t ∈ S, 0 < t ∧ t ≤ 1 ∧ c t ≠ 0 ∧ ∃ r : ℤ, (c t:ℝ) * t = r) →
    ∑ t ∈ S, (c t:ℝ) * t ^ s ≠ 0

theorem exceptional_probes : Set.Countable {s | ¬separatesProfiles s} := by
  classical
  let bad (S : Finset ℝ) (d : S → ℤ) := {s : ℝ | ∃ c : ℝ → ℤ, S.Nonempty ∧
    (∀ t ∈ S, 0 < t ∧ c t ≠ 0) ∧ (∀ t : S, c t = d t) ∧
    ∑ t ∈ S, (c t:ℝ) * t ^ s = 0}
  have hf (S : Finset ℝ) (d : S → ℤ) : (bad S d).Finite := by
    by_contra! hi
    obtain ⟨B,hB,hc⟩ := hi.exists_subset_card_eq S.card
    obtain ⟨s,c,⟨t,ht⟩,hd,hf,_⟩ := hi.nonempty
    have h := distinct_zeros S B (fun t => (c t:ℝ)) (fun t ht => (hd t ht).1)
      ⟨t,ht,by exact_mod_cast (hd t ht).2⟩ (by
        intro x hx
        obtain ⟨c',_,_,hf',he⟩ := hB hx
        rw [← he]
        exact sum_congr rfl fun u hu => by
          rw [show c u = c' u from (hf ⟨u,hu⟩).trans (hf' ⟨u,hu⟩).symm])
    omega
  let Q := fun A : Finset ℚ => A.image (fun r : ℚ => (r:ℝ))
  apply Set.Countable.mono (s₂ := ⋃ A : Finset ℚ, ⋃ d : Q A → ℤ, bad (Q A) d)
    _ (Set.countable_iUnion fun A => Set.countable_iUnion fun d => (hf _ d).countable)
  intro s hs
  change ¬separatesProfiles s at hs
  unfold separatesProfiles at hs
  push Not at hs
  obtain ⟨S,c,hn,hd,hz⟩ := hs
  have hr (t : ℝ) (ht : t ∈ S) : ∃ v : ℚ, (v:ℝ) = t := by
    obtain ⟨_,_,hc,r,hr⟩ := hd t ht
    exact ⟨(r:ℚ)/c t,by
      rw [Rat.cast_div,Rat.cast_intCast,Rat.cast_intCast,← hr,
        mul_div_cancel_left₀ _ (by exact_mod_cast hc)]⟩
  choose! v hv using hr
  have he : Q (S.image v) = S := by
    unfold Q
    rw [image_image]
    exact image_congr (g := id) (fun t ht => hv t ht) |>.trans image_id
  refine Set.mem_iUnion.mpr ⟨S.image v,?_⟩
  rw [he]
  exact Set.mem_iUnion.mpr ⟨fun t => c t,c,hn,fun t ht => ⟨(hd t ht).1,(hd t ht).2.2.1⟩,
    fun _ => rfl,hz⟩

theorem ae_separates : ∀ᵐ s : ℝ, separatesProfiles s :=
  ae_iff.mpr (exceptional_probes.measure_zero _)

variable {E K E' K' : Type} [Fintype E] [DecidableEq E] [Fintype K]
    [Fintype E'] [DecidableEq E'] [Fintype K']
    {Z : Matrix K E ℂ} {Y : Matrix K' E' ℂ} {b c : ℝ}
    {p : Finset E → ℝ} {q : Finset E' → ℝ}

theorem universal_recovery {s : ℝ} (hs : separatesProfiles s)
    (hp : OptimalMix Z b p) (hb : 0 < b) (hb' : b < 1)
    (hq : OptimalMix Y c q) (hc : 0 < c) (hc' : c < 1)
    (he : probe p s = probe q s) : SameProfile Z p Y q := by
  by_contra hn
  apply hs _ _ ((disagreement_iff hp hb hb' hq hc hc').mpr hn) _ (by
    rw [← probe_difference,he,sub_self])
  intro t ht
  obtain ⟨h₁,h₂,h₃,_,h₄⟩ := disagreement_data hp hb hb' hq hc hc'
    (le_max_left (Fintype.card E) (Fintype.card E')) (le_max_right _ _) t ht
  exact ⟨h₁,h₂,h₃,h₄⟩

theorem explicit_recovery (hp : OptimalMix Z b p) (hb : 0 < b) (hb' : b < 1)
    (hq : OptimalMix Y c q) (hc : 0 < c) (hc' : c < 1)
    (he : probe p explicitProbe = probe q explicitProbe) : SameProfile Z p Y q :=
  universal_recovery explicit_probe hp hb hb' hq hc hc' he

omit [Fintype K] [Fintype K'] in
theorem profile_levels (hh : SameProfile Z p Y q) :
    positiveLevels p = positiveLevels q := by
  have h {F : Type} [Fintype F] [DecidableEq F] (v : Finset F → ℝ) (t : ℝ) :
      t ∈ positiveLevels v ↔ 0 < t ∧ 0 < (levelSet v t).card := by
    simp [positiveLevels,levelSet,Finset.card_pos,Finset.Nonempty,and_comm]
  ext t
  rw [h,h]
  exact and_congr_right fun ht => by rw [(hh t ht).1]

theorem explicit_irrational : ¬ ∃ s : ℚ, (s:ℝ) = explicitProbe := by
  rintro ⟨s,hs⟩
  have h₀ : 0 ≤ s := Rat.cast_nonneg (K := ℝ) |>.mp (hs.symm ▸ explicit_probe_mem.1.le)
  obtain ⟨m,r,n,u,Z,Y,p,q,hp,hq,_,_,_,_,h₁,h₂,h₃⟩ :=
    rational_collision {s} (by simpa using h₀) (k := 1) (by simp)
  have hv := h₃ s (mem_singleton_self _)
  rw [hs] at hv
  have hh := explicit_recovery hp (by norm_num) (by norm_num) hq (by norm_num) (by norm_num) hv
  exact h₂ (profile_levels hh ▸ h₁)

end ATG.A
