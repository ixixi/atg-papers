module

public import ATG.Graphs.CycleLimit

/-! Convergence through the opening estimates. -/

@[expose] public section
noncomputable section
namespace ATG.Graphs

open ATG.A ATG.Types Filter Topology Real Finset Equiv
open scoped Classical

variable {f : Evaluation} {m : ℕ}

theorem packing_limit (hm : 0 < m) :
    Tendsto (fun N : ℕ => 3/2 / ((N/m:ℕ):ℝ)) atTop (𝓝 (0:ℝ)) := by
  have hh : Tendsto (fun N : ℕ => N/m) atTop atTop := tendsto_atTop.2 fun b =>
    (eventually_ge_atTop (b*m)).mono fun _ h => (Nat.le_div_iff_mul_le hm).mpr h
  exact tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hh)

theorem cycle_cauchy (hf : Both f) : CauchySeq (cycleGain f) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨m,hm,he⟩ := ((eventually_ge_atTop 2).and
    (opening_limit.eventually (gt_mem_nhds (by positivity : 0 < ε/3)))).exists
  obtain ⟨k,hk⟩ := eventually_atTop.1 ((packing_limit (by omega : 0<m)).eventually
    (gt_mem_nhds (by positivity : 0 < ε/3)))
  refine ⟨max m k,fun i hi j hj => ?_⟩
  rw [Real.dist_eq,abs_lt]
  obtain ⟨hi,hi'⟩ := max_le_iff.mp hi
  obtain ⟨hj,hj'⟩ := max_le_iff.mp hj
  constructor <;> linarith only [he,hk i hi',hk j hj',cycle_upper hf hm hi,cycle_lower hf hm hi,
    cycle_upper hf hm hj,cycle_lower hf hm hj]

theorem cycle_limit (hf : Both f) :
    ∃ g : ℝ, Tendsto (cycleGain f) atTop (𝓝 g) ∧ ∀ m : ℕ, 2 ≤ m →
      |cycleGain f m - g| ≤ opening m := by
  obtain ⟨g,hg⟩ := cauchySeq_tendsto_of_complete (cycle_cauchy hf)
  refine ⟨g,hg,fun m hm => ?_⟩
  have hx := le_of_tendsto hg ((eventually_ge_atTop m).mono fun _ h => cycle_upper hf hm h)
  have ht := (tendsto_const_nhds (x:=cycleGain f m - opening m)).sub
    (packing_limit (by omega : 0<m))
  rw [sub_zero] at ht
  have hy := le_of_tendsto_of_tendsto ht hg
    ((eventually_ge_atTop m).mono fun _ h => cycle_lower hf hm h)
  rw [abs_le]
  constructor <;> linarith

end ATG.Graphs
