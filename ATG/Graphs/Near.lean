module

public import ATG.Graphs.Sampling

/-! The first-order loss at the complete bipartite graph. The two
alphabet sizes may grow at unrelated rates. -/

@[expose] public section
noncomputable section
namespace ATG.Graphs

open ATG.A ATG.Types Filter Topology Real Finset
open scoped Classical

variable {f : Evaluation} {E I J : ℕ → Type}
  [∀ k, Fintype (E k)] [∀ k, Fintype (I k)] [∀ k, Fintype (J k)]
  [∀ k, Nonempty (E k)] [∀ k, Nonempty (I k)] [∀ k, Nonempty (J k)]
  {x : ∀ k, E k → I k} {y : ∀ k, E k → J k}

theorem sample_upper {a : ℝ} {n : ℕ} (hf : Both f)
    (hi : ∀ k, Function.Injective (pair (x k) (y k))) (h : ∀ k, 0 < holes (E k) (I k) (J k))
    (hs : Tendsto (fun k => scatter (x k) (y k)) atTop (𝓝 0))
    (hn : 1 < n) (ha : 1/2-squareRate f (Fin n) < a) :
    ∀ᶠ k in atTop, loss f (x k) (y k) / holes (E k) (I k) (J k) < a := by
  have : NeZero n := ⟨by omega⟩
  have hr := (holes_tendsto h hs).const_sub 1
  have ht := (tendsto_const_nhds (x:=(1:ℝ))).div (hr.const_mul 2) (by norm_num)
  have hu := hs.div ((hr.pow 2).const_mul 2) (by norm_num)
  have hv := ((hs.const_mul ((sideLength (Fin n))^2)).const_sub 1).const_mul (squareRate f (Fin n))
  have hh := (ht.add hu).sub hv
  simp only [sub_zero,mul_one,one_pow,zero_div,add_zero,mul_zero] at hh
  filter_upwards [hh.eventually (gt_mem_nhds ha)] with k hk
  apply lt_of_le_of_lt _ hk
  exact (loss_ratio_upper hf (hi k) (h k)).trans (sub_le_sub_left
    (sample_estimate (Fin n) hf (hi k) (h k) (by simpa [sideLength] using hn)) _)

theorem first_order (hf : Both f)
    (hi : ∀ k, Function.Injective (pair (x k) (y k))) (h : ∀ k, 0 < holes (E k) (I k) (J k))
    (hs : Tendsto (fun k => scatter (x k) (y k)) atTop (𝓝 0)) :
    Tendsto (fun k => loss f (x k) (y k) / holes (E k) (I k) (J k)) atTop
      (𝓝 (coefficient f)) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    exact Eventually.of_forall fun k => ha.trans_le (loss_ratio_basic hf (hi k) (h k))
  intro a ha
  have he := ((square_limit hf).const_sub (1/2:ℝ)).eventually (gt_mem_nhds ha)
  obtain ⟨n,hn,hu⟩ := ((eventually_gt_atTop (1:ℕ)).and he).exists
  exact sample_upper hf hi h hs hn hu

theorem first_order_iff (hf : Both f) (hc : 0 < coefficient f)
    (hi : ∀ k, Function.Injective (pair (x k) (y k))) (h : ∀ k, 0 < holes (E k) (I k) (J k))
    (hr : Tendsto (fun k => holes (E k) (I k) (J k)) atTop (𝓝 0)) :
    Tendsto (fun k => loss f (x k) (y k) / holes (E k) (I k) (J k)) atTop
      (𝓝 (coefficient f)) ↔ Tendsto (fun k => scatter (x k) (y k)) atTop (𝓝 0) :=
  ⟨scatter_necessary hf hc hi h hr,first_order hf hi h⟩

end ATG.Graphs
