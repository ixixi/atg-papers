module

public import ATG.Graphs.Dilute

/-! A lower bound on the deficit from the column mass forbidden
in each row. -/

@[expose] public section
noncomputable section
namespace ATG.Graphs

open ATG.A ATG.Types ATG.B.Cycle Filter Topology Real Finset Equiv
open scoped Classical

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J] {p : A → ℝ}
  {f : Evaluation} {u : ℝ} {x : A → I} {y : A → J}

theorem bool_joint {l r : A → Bool} {a b : ℝ} (hp : p ∈ laws A)
    (hl : marginal l p true = a) (hr : marginal r p true = b)
    (h : marginal (pair l r) p (true,true) = 0) :
    marginal (pair l r) p = three a b := by
  have h₁ := row_pair_sum l r p true
  have h₂ := row_pair_sum l r p false
  have h₃ := row_pair_sum r l p true
  have he (i j : Bool) : marginal (pair r l) p (i,j) = marginal (pair l r) p (j,i) := by
    simp [marginal,pair,and_comm]
  rw [Fintype.sum_bool,h,hl] at h₁
  rw [Fintype.sum_bool,bool_mass hp hl] at h₂
  rw [Fintype.sum_bool,he,he,h,hr] at h₃
  simp only [coin,Bool.false_eq_true,ite_false] at h₂
  funext ⟨i,j⟩
  cases i <;> cases j <;> simp only [three,cell] <;> linarith

theorem dilute_corner (x : A → I) (y : A → J) (p : A → ℝ) (u : ℝ)
    (i : I) (b : J → Bool) (h : ∀ a, x a = i → b (y a) = false) :
    marginal (pair (isRow i ∘ Prod.fst) (b ∘ Prod.snd)) (dilute x y p u) (true,true) = 0 := by
  rw [dilute,liftedLaw,erasedLaw,marginal_blend,← push_twice,← push_twice]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,marginal]
  have hj : (∑ d, if pair (isRow i ∘ Prod.fst) (b ∘ Prod.snd)
      (pair (some ∘ x) y d) = (true,true) then p d else 0) = 0 := by
    apply sum_eq_zero
    intro d _
    simp [pair,isRow]
    intro hd
    simp [h d hd]
  simpa [Function.comp_apply,pair,isRow,mul_ite] using congrArg (u * ·) hj

def missingMass (y : A → J) (p : A → ℝ) (b : J → Bool) := marginal (b ∘ y) p true

theorem row_pair (hp : p ∈ laws A) (hu : 0 ≤ u) (hu' : u ≤ 1)
    (i : I) (b : J → Bool) (h : ∀ a, x a = i → b (y a) = false) :
    marginal (pair (isRow i ∘ Prod.fst) (b ∘ Prod.snd)) (dilute x y p u) =
      three (u*marginal x p i) (missingMass y p b) := by
  apply bool_joint (dilute_law x y hp hu hu')
  · rw [dilute_row x y hp hu hu']
    rfl
  · rw [push_twice,dilute_right,← push_twice]
    rfl
  exact dilute_corner x y p u i b h


theorem forbidden_row (hf : Both f) (hp : p ∈ laws A) (i : I) (b : J → Bool)
    (h : ∀ a, x a = i → b (y a) = false) (hb : missingMass y p b < 1) :
    ∀ᶠ u in 𝓝[>] (0:ℝ), u*marginal x p i * rareBound f (u*marginal x p i) (missingMass y p b) ≤
      deficit f (isRow i ∘ Prod.fst) Prod.snd (dilute x y p u) := by
  have hx := marginal_mem x hp
  have hy := (marginal_mem (b ∘ y) hp).1 true
  have ht := Ioo_mem_nhdsGT (sub_pos.mpr hb)
  filter_upwards [ht,Ioo_mem_nhdsGT (show (0:ℝ)<1 from one_pos)] with u hu hv
  have hu' := mul_le_of_le_one_right hu.1.le (law_le_one hx i)
  have hh := rare_deficit hf (mul_nonneg hu.1.le (hx.1 i)) (show 0 ≤ missingMass y p b from hy)
    (by linarith [hu.2])
  have hd := dilute_law x y hp hu.1.le hv.2.le
  rw [threeDeficit,← row_pair hp hu.1.le hv.2.le i b h,
    deficit_push hf.1.1 hf.1.2 _ _ _ hd] at hh
  apply hh.trans
  exact deficit_coarse_right hf _ (b:=b ∘ Prod.snd) hd (fun _ _ he => congrArg b he)

theorem forbidden_sum (hf : Both f) (hp : p ∈ laws A) (b : I → J → Bool)
    (h : ∀ i a, x a = i → b i (y a) = false) (hb : ∀ i, missingMass y p (b i) < 1) :
    ∀ᶠ u in 𝓝[>] (0:ℝ),
      (∑ i, marginal x p i * rareBound f (u*marginal x p i) (missingMass y p (b i))) ≤
        deficit f x y p + u/2 := by
  have : Nonempty A := laws_nonempty hp
  have : Nonempty I := Nonempty.map x ‹Nonempty A›
  have ht := eventually_all.mpr (fun i => forbidden_row hf hp i (b i) (h i) (hb i))
  filter_upwards [ht,Ioo_mem_nhdsGT (show (0:ℝ)<1 from one_pos)] with u hu hv
  have hh := (sum_le_sum (s:=univ) (fun i _ => hu i)).trans (dilute_match hf x y hp hv.1.le hv.2)
  apply le_of_mul_le_mul_left _ hv.1
  rw [mul_sum]
  simp only [← mul_assoc] at hh ⊢
  linarith only [hh]

theorem forbidden_bound (hf : Both f) (hp : p ∈ laws A) (b : I → J → Bool)
    (h : ∀ i a, x a = i → b i (y a) = false) (hb : ∀ i, missingMass y p (b i) < 1) :
    coefficient f * (∑ i, marginal x p i * (-log (1-missingMass y p (b i)))) ≤
      deficit f x y p := by
  have ht := tendsto_finsetSum univ fun i _ =>
    ((rare_limit f (marginal x p i) (hb i)).const_mul (marginal x p i)).mono_left
      (nhdsWithin_le_nhds (s:=Set.Ioi 0))
  have hu : Tendsto (fun u : ℝ => u) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hv := (tendsto_const_nhds (x:=deficit f x y p)).add (hu.div_const 2)
  rw [zero_div,add_zero] at hv
  have hh := le_of_tendsto_of_tendsto ht hv (forbidden_sum hf hp b h hb)
  rw [mul_sum]
  apply le_trans _ hh
  exact sum_le_sum fun _ _ => le_of_eq (by ring)

end ATG.Graphs
