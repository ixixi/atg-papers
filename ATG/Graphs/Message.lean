module

public import ATG.Graphs.SameLaw

/-! Editing a sample by a common message. The charge at the empirical
level is the entropy of the edits with the three-site coefficient. -/

@[expose] public section
noncomputable section
namespace ATG.Graphs

open ATG.A ATG.Types Filter Topology Real Finset Equiv
open scoped Classical

variable {D E I J K L W : Type} [Fintype D] [Fintype E] [Fintype I] [Fintype J]
  [Fintype K] [Fintype L] [Fintype W] {f : Evaluation}

omit [Fintype W] in
theorem fee_message [Nonempty D] (hf : LocalRules f) (hp : Multiplicative f)
    (x : D → I) (y : D → J) (u : D → K) (v : D → L) (w : D → W)
    (hx : ∀ a b, x a = x b → w a = w b → u a = u b)
    (hy : ∀ a b, y a = y b → w a = w b → v a = v b) :
    fee f u v ≤ fee f x y + 3/2 * extent w := by
  let A := ↥(univ.image w)
  let p := fun d : D => (d,(⟨w d,mem_image_of_mem _ (mem_univ d)⟩ : A))
  have hh := fee_le hf hp (Prod.map x (id : A → A)) (Prod.map y id) u v p
    (fun a b h => hx a b (congrArg Prod.fst h) (congrArg (fun z => z.2.val) h))
    (fun a b h => hy a b (congrArg Prod.fst h) (congrArg (fun z => z.2.val) h))
  change _ ≤ 3/2 * log (f _) at hh
  have hv := volume_pos w
  rw [edges_blocks hf hp,show Fintype.card A = volume w from Fintype.card_coe _,
    log_mul (edges_pos hf hp x y).ne' (by positivity),mul_add] at hh
  exact hh

variable [DecidableEq D]

omit [Fintype W] in
theorem class_message (hf : LocalRules f) (hp : Multiplicative f)
    (x : D → I) (y : D → J) (u : D → K) (v : D → L) (w : D → W)
    (hx : ∀ a b, x a = x b → w a = w b → u a = u b)
    (hy : ∀ a b, y a = y b → w a = w b → v a = v b) :
    classFee f u v ≤ classFee f x y + 3/2 * extent (permWord w) := by
  apply fee_message hf hp _ _ _ _ _
  · exact fun a b h k => funext fun d => hx _ _ (congrFun h d) (congrFun k d)
  exact fun a b h k => funext fun d => hy _ _ (congrFun h d) (congrFun k d)

theorem empirical_message [Nonempty D] (hf : LocalRules f) (hp : Multiplicative f)
    (x : D → I) (y : D → J) (u : D → K) (v : D → L) (w : D → W)
    (hx : ∀ a b, x a = x b → w a = w b → u a = u b)
    (hy : ∀ a b, y a = y b → w a = w b → v a = v b) :
    empiricalFee f u v ≤ empiricalFee f x y + 3/2 * entropy (empirical w) := by
  apply le_of_tendsto_of_tendsto (empiricalFee_tendsto hf hp u v)
    ((empiricalFee_tendsto hf hp x y).add ((extent_tendsto w).const_mul (3/2)))
  filter_upwards with n
  have h := class_message hf hp (copies x n) (copies y n) (copies u n) (copies v n)
    (copies w n) (fun a b => hx a.2 b.2) (fun a b => hy a.2 b.2)
  rw [← mul_div_assoc,← add_div]
  exact div_le_div_of_nonneg_right h (by positivity)

end ATG.Graphs
