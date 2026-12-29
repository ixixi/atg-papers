module

public import ATG.Graphs.Kernel

/-! When the other conditional law factors through the coarse
observation, local refinement leaves the gain unchanged. -/

@[expose] public section
noncomputable section
namespace ATG.Graphs

open ATG.A ATG.Types Filter Topology Real Finset Equiv
open scoped Classical

variable {A I J K : Type} [Fintype A] [Fintype I] [Fintype J] [Fintype K]
  {f : Evaluation} {p : A → ℝ} {x : A → I} {y : A → J} {b : I → K} {c : K → J → ℝ}

theorem information_channel (h : p ∈ channelLaws x y (c ∘ b)) :
    information x y p = information (b ∘ x) y p := by
  rw [information,information,entropy_channel h,entropy_channel (channel_transform b h)]
  simp only [Function.comp_apply]
  ring

def selection (x : A → I) (b : I → K) (s : K → I) := pair (b ∘ x) (s ∘ b ∘ x)

theorem selected_channel (h : p ∈ channelLaws x y (c ∘ b)) (s : K → I) :
    marginal (pair (selection x b s) y) p ∈
      channelLaws Prod.fst Prod.snd (c ∘ Prod.fst) := by
  apply channel_push
  exact channel_transform (pair b (s ∘ b)) h

omit [Fintype J] in
theorem decision_mix (h : p ∈ channelLaws x y (c ∘ b))
    {d : K → I → ℝ} (hd : ∀ k, d k ∈ laws I)
    (hw : ∀ k i, marginal b (marginal x p) k * d k i =
      if b i = k then marginal x p i else 0) :
    (∑ s : K → I, decisionWeight d s • marginal (pair (selection x b s) y) p) =
      marginal (pair (pair (b ∘ x) x) y) p := by
  have hr : p ∈ channelLaws (pair (b ∘ x) x) y (c ∘ Prod.fst) :=
    channel_transform (pair b id) h
  have ht (s : K → I) : p ∈ channelLaws (selection x b s) y (c ∘ Prod.fst) :=
    channel_transform (pair b (s ∘ b)) h
  funext ⟨⟨k,i⟩,j⟩
  rw [Finset.sum_apply,hr.2,marginal_refine,← hw]
  simp only [Pi.smul_apply,smul_eq_mul,show ∀ s, marginal (pair (selection x b s) y) p ((k,i),j) =
    marginal (selection x b s) p (k,i) * c k j from fun s => (ht s).2 _ _]
  have he (s : K → I) : decisionWeight d s *
      (marginal (selection x b s) p (k,i) * c k j) =
      (if s k = i then decisionWeight d s else 0) * (marginal b (marginal x p) k * c k j) := by
    rw [show selection x b s = pair (b ∘ x) (s ∘ (b ∘ x)) from rfl,
      marginal_select,push_twice]
    split <;> simp
  simp_rw [he]
  rw [← sum_mul,decision_marginal hd]
  simp only [Function.comp_apply]
  ring


theorem gain_refine (hf : LocalRules f) (hm : Multiplicative f)
    (h : p ∈ channelLaws x y (c ∘ b)) :
    gain f x y p = gain f (b ∘ x) y p := by
  apply le_antisymm
  · have ht := deficit_coarse hf hm (x:=x) (b:=b ∘ x) y h.1
      (fun a k he => congrArg b he)
    rw [gain,gain,information_channel h]
    exact sub_le_sub_left ht _
  obtain ⟨d,hd,hw⟩ := reverse_kernel _ (marginal_mem x h.1) b
  have hw' := disclosure hf hm (decision_law hd) (selected_channel h)
  have he (s : K → I) :
      gain f Prod.fst Prod.snd (marginal (pair (selection x b s) y) p) = gain f (b ∘ x) y p := by
    rw [gain_push hf hm Prod.fst Prod.snd _ h.1]
    change gain f (selection x b s) y p = _
    apply gain_congr hf hm h.1 _ (fun _ _ => Iff.rfl)
    intro a k
    exact ⟨fun h' => congrArg Prod.fst h',fun h' => Prod.ext h' (congrArg s h')⟩
  simp_rw [he] at hw'
  rw [decision_mix h hd hw,← sum_mul,(decision_law hd).2,one_mul,
    gain_push hf hm Prod.fst Prod.snd _ h.1] at hw'
  apply hw'.trans_eq
  apply gain_congr hf hm h.1 _ (fun _ _ => Iff.rfl)
  intro a k
  exact ⟨fun h' => congrArg Prod.snd h',fun h' => Prod.ext (congrArg b h') h'⟩

theorem deficit_refine (hf : LocalRules f) (hm : Multiplicative f)
    (h : p ∈ channelLaws x y (c ∘ b)) :
    deficit f x y p = deficit f (b ∘ x) y p := by
  have hu := gain_refine hf hm h
  rw [gain,gain,information_channel h] at hu
  exact sub_right_injective hu

theorem gain_refine_right (hf : Both f) (h : p ∈ channelLaws x y (c ∘ b)) :
    gain f y x p = gain f y (b ∘ x) p := by
  rw [← gain_reverse,← gain_reverse f]
  exact gain_refine hf.2.1 hf.2.2 h

end ATG.Graphs
