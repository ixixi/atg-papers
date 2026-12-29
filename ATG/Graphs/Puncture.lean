module

public import ATG.Graphs.Relabel

/-! A square with one missing pair realizes the balanced three-edge
law, even when several other rows or columns have a common label. -/

@[expose] public section
noncomputable section
namespace ATG.Graphs

open ATG.A ATG.Types Filter Topology Real Finset
open scoped Classical

variable {L I J : Type} [Fintype L] [DecidableEq L] [Fintype I] [Fintype J] {f : Evaluation}

def puncture (a b : L) (z : L × L) : ℝ := if z = (a,b) then 0 else 1

def isMark (a i : L) := decide (i=a)

def sideLength (L : Type) [Fintype L] : ℝ := Fintype.card L

def leafMass (L : Type) [Fintype L] := 1 / (sideLength L + 1)

def markedChannel (b : L) (i : Bool) (j : L) :=
  if i then (if j = b then 0 else (1:ℝ)/(sideLength L - 1)) else 1/sideLength L

theorem puncture_total (a b : L) : total (puncture a b) = (sideLength L)^2-1 := by
  have h (z : L × L) : puncture a b z = 1 - if z = (a,b) then 1 else 0 := by
    unfold puncture
    split <;> simp
  simp [total,h,sum_sub_distrib,Fintype.card_prod,sideLength,pow_two]

theorem puncture_law (h : 1 < sideLength L) (a b : L) :
    normalized (puncture a b) ∈ laws (L × L) :=
  normalized_law (fun _ => by unfold puncture; split <;> norm_num)
    (by rw [puncture_total]; nlinarith)

theorem puncture_row (a b i : L) :
    marginal Prod.fst (normalized (puncture a b)) i =
      (sideLength L - if i=a then 1 else 0) / ((sideLength L)^2-1) := by
  rw [marginal_normalized,puncture_total,← row_pair_sum Prod.fst Prod.snd,
    show pair (Prod.fst (α:=L) (β:=L)) Prod.snd = id from rfl,marginal_id]
  have he (j : L) : puncture a b (i,j) = 1 - if i=a ∧ j=b then 1 else 0 := by
    simp [puncture]
    split <;> simp
  simp only [he,sum_sub_distrib]
  by_cases hi : i=a <;> simp [hi,sideLength]

theorem puncture_joint_swap (a b : L) :
    marginal (pair Prod.snd Prod.fst) (normalized (puncture a b)) = normalized (puncture b a) := by
  funext ⟨i,j⟩
  rw [marginal,sum_eq_single (j,i)]
  · simp [normalized,puncture_total,puncture,pair,and_comm]
  · rintro ⟨s,t⟩ _ he
    simp [pair] at *
    exact fun h => fun h' => (he h' h).elim
  simp

theorem puncture_col (a b j : L) :
    marginal Prod.snd (normalized (puncture a b)) j =
      (sideLength L - if j=b then 1 else 0) / ((sideLength L)^2-1) := by
  rw [← puncture_row b a j,← puncture_joint_swap a b,← push_twice]
  rfl


theorem puncture_entry (h : 1 < sideLength L) (a b i j : L) :
    normalized (puncture a b) (i,j) =
      marginal Prod.fst (normalized (puncture a b)) i * markedChannel b (isMark a i) j := by
  rw [puncture_row,normalized,puncture_total]
  have hl : 0 < sideLength L := by linarith
  have hm : 0 < sideLength L - 1 := by linarith
  by_cases hi : i=a <;> by_cases hj : j=b <;>
    simp [puncture,isMark,markedChannel,hi,hj] <;> field_simp

theorem puncture_left (h : 1 < sideLength L) (a b : L) :
    normalized (puncture a b) ∈ channelLaws Prod.fst Prod.snd (markedChannel b ∘ isMark a) := by
  refine ⟨puncture_law h a b,fun i j => ?_⟩
  rw [show pair (Prod.fst (α:=L) (β:=L)) Prod.snd = id from rfl,marginal_id]
  exact puncture_entry h a b i j

theorem puncture_right (h : 1 < sideLength L) (a b : L) :
    normalized (puncture a b) ∈ channelLaws Prod.snd Prod.fst (markedChannel a ∘ isMark b) := by
  refine ⟨puncture_law h a b,fun i j => ?_⟩
  rw [puncture_joint_swap,puncture_entry h,puncture_col,puncture_row]
  rfl

omit [DecidableEq L] in
theorem mark_mass (h : 1 < sideLength L) :
    (sideLength L - 1) / ((sideLength L)^2 - 1) = leafMass L := by
  have hs : 0 < (sideLength L)^2-1 := by nlinarith
  have hl : 0 < sideLength L + 1 := by linarith
  rw [leafMass]
  field_simp
  ring

theorem puncture_three (h : 1 < sideLength L) (a b : L) :
    marginal (pair (isMark a ∘ Prod.fst) (isMark b ∘ Prod.snd)) (normalized (puncture a b)) =
      three (leafMass L) (leafMass L) := by
  apply bool_joint (puncture_law h a b)
  · rw [push_twice,marginal,sum_eq_single a]
    · simp [isMark,puncture_row,mark_mass h]
    · intro i _ hi
      simp [isMark,hi]
    simp
  · rw [push_twice,marginal,sum_eq_single b]
    · simp [isMark,puncture_col,mark_mass h]
    · intro i _ hi
      simp [isMark,hi]
    simp
  apply sum_eq_zero
  rintro ⟨i,j⟩ _
  by_cases hi : i=a <;> by_cases hj : j=b <;> simp [pair,isMark,hi,hj,normalized,puncture]



def squareRate (f : Evaluation) (L : Type) [Fintype L] :=
  ((sideLength L)^2-1) * threeGain f (leafMass L) (leafMass L)

omit [DecidableEq L] in
theorem square_rate_formula (h : 1 < sideLength L) (f : Evaluation) :
    squareRate f L =
      (1-2*leafMass L)*threeGain f (leafMass L) (leafMass L)/(leafMass L)^2 := by
  have hl : 0 < sideLength L + 1 := by linarith
  rw [squareRate]
  unfold leafMass
  field_simp
  ring

omit [DecidableEq L] in
theorem square_nonneg (hf : Both f) (h : 1 < sideLength L) : 0 ≤ squareRate f L := by
  have hl : 0 < leafMass L := by
    rw [leafMass]
    have : 0 < sideLength L := by linarith
    positivity
  have he : leafMass L + leafMass L ≤ 1 := by
    rw [leafMass,← add_div,div_le_iff₀ (by linarith)]
    linarith
  exact mul_nonneg (by nlinarith) (gain_nonneg hf _ _ (three_law hl.le hl.le he))

theorem square_limit (hf : Both f) :
    Tendsto (fun n : ℕ => squareRate f (Fin n)) atTop (𝓝 (alpha f)) := by
  have ht : Tendsto (fun n : ℕ => leafMass (Fin n)) atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    simp only [leafMass,sideLength,Fintype.card_fin]
    exact ⟨tendsto_const_nhds.div_atTop (tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop),
      Eventually.of_forall fun n => show 0 < 1/((n:ℝ)+1) by positivity⟩
  apply ((balanced_limit hf).comp ht).congr'
  filter_upwards [eventually_gt_atTop (1:ℕ)] with n hn
  exact (square_rate_formula (by simpa [sideLength] using hn : 1 < sideLength (Fin n)) f).symm

theorem puncture_price (hf : Both f) (h : 1 < sideLength L) (a b : L)
    (s : L → I) (t : L → J) (hs : ∀ i, s i = s a → i = a) (ht : ∀ j, t j = t b → j = b) :
    weightedGain f (s ∘ Prod.fst) (t ∘ Prod.snd) (puncture a b) = squareRate f L := by
  have hs' : (fun i => decide (i=s a)) ∘ s = isMark a := by
    ext i
    simp [isMark,show s i = s a ↔ i=a from ⟨hs i,fun hi => congrArg s hi⟩]
  have ht' : (fun j => decide (j=t b)) ∘ t = isMark b := by
    ext j
    simp [isMark,show t j = t b ↔ j=b from ⟨ht j,fun hj => congrArg t hj⟩]
  rw [weightedGain,puncture_total,gain_relabel hf (puncture_left h a b) (puncture_right h a b)
    _ _ hs' ht',squareRate,threeGain,← puncture_three h a b,gain_push hf.1.1 hf.1.2 _ _ _
      (puncture_law h a b)]
  rfl


end ATG.Graphs
