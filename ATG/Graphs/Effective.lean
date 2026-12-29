module

public import ATG.Graphs.Mass

/-! Degree-sensitive path extraction, with the uniform three-edge gain as the only price-dependent parameter. -/

@[expose] public section
noncomputable section
namespace ATG.Graphs

open ATG.A ATG.Types Filter Topology Real Finset Equiv
open scoped Classical

open ATG.B

variable {E I J : Type} [Fintype E] [Fintype I] [Fintype J] {p : E → ℝ}
  {x : E → I} {y : E → J} {z a b : E} {f : Evaluation} {θ : ℝ}

theorem scaled_path (hf : Both f) (hp : p ∈ laws E) (hi : Function.Injective (pair x y))
    (hr : Path x y z a b) (hθ : 0 < θ) (hw : ∀ e, weight x y p e = θ)
    (hz : 0 < p z) :
    3*(θ / (pathMass x p z a * pathMass y p z b)) * threeGain f (1/3) (1/3) ≤
      gain f x y p := by
  let r := selectBit (x z) (x a)
  let s := selectBit (y z) (y b)
  let R := pathMass x p z a
  let S := pathMass y p z b
  have hR : 0 < R := lt_max_of_lt_left (hz.trans_le (le_marginal x hp z))
  have hS : 0 < S := lt_max_of_lt_left (hz.trans_le (le_marginal y hp z))
  let u := fun i => marginal x p (r i) / R
  let v := fun j => marginal y p (s j) / S
  have hu (i) : u i ∈ Set.Icc (0:ℝ) 1 := by
    refine ⟨div_nonneg ((marginal_mem x hp).1 _) hR.le,(div_le_one hR).mpr ?_⟩
    cases i <;> exact (by simp [r,R,pathMass,selectBit])
  have hv (j) : v j ∈ Set.Icc (0:ℝ) 1 := by
    refine ⟨div_nonneg ((marginal_mem y hp).1 _) hS.le,(div_le_one hS).mpr ?_⟩
    cases j <;> exact (by simp [s,S,pathMass,selectBit])
  have ht := restrict_gain hf (marginal_mem (pair x y) hp) hu hv (bit_injective (row_ne hr))
    (bit_injective (column_ne hr))
  have he : (fun t : Bool × Bool => v t.2 * (u t.1 * marginal (pair x y) p (r t.1,s t.2))) =
      fun t => θ/(R*S) * (if t = (true,true) then 0 else 1) := by
    funext ⟨i,j⟩
    by_cases h : i=true ∧ j=true
    · obtain ⟨rfl,rfl⟩ := h
      have hn (e : E) : pair x y e ≠ (x a,y b) :=
        fun he => hr.2.2 e (congrArg Prod.fst he) (congrArg Prod.snd he)
      simp [r,s,selectBit,marginal,hn]
    obtain ⟨hr',hs',_⟩ := path_cell hr i j h
    let e := pathCell z a b i j
    have hh : (r i,s j) = pair x y e := Prod.ext hr'.symm hs'.symm
    have hu' : r i = x e := hr'.symm
    have hv' : s j = y e := hs'.symm
    have hm : marginal (pair x y) p (pair x y e) = p e := by simp [marginal,hi.eq_iff]
    simp only [hh,hm,Prod.mk.injEq,ite_eq_right h,mul_one]
    simp only [u,v,hu',hv']
    rw [← hw e,weight]
    field_simp
  change weightedGain f Prod.fst Prod.snd (fun t : Bool × Bool => v t.2 * (u t.1 *
    marginal (pair x y) p (r t.1,s t.2))) ≤ _ at ht
  rw [he,tilt_cost (by positivity : 0 < θ/(R*S)) le_rfl,tilted_zero,add_zero,
    gain_push hf.1.1 hf.1.2 Prod.fst Prod.snd _ hp] at ht
  exact ht

theorem degree_cube {m d u v : ℝ} (hm : 0 < m) (hd : 0 < d) (hu : 0 < u)
    (hv : 0 < v) (hθ : 0 < θ) (h : 1 ≤ m^3 * θ) (h' : u^3 * v^3 ≤ d^2 * θ^2) :
    1 ≤ m * d^((2:ℝ)/3) * (θ / (u*v)) := by
  have he : (d ^ ((2:ℝ)/3))^3 = d^2 := by
    rw [← Real.rpow_mul_natCast hd.le]
    norm_num
  apply le_of_pow_le_pow_left₀ (by norm_num : (3:ℕ) ≠ 0) (by positivity)
  rw [one_pow,mul_pow,mul_pow,he,div_pow,mul_pow,← mul_div_assoc,one_le_div (by positivity)]
  exact h'.trans (by linarith only [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ d^2*θ^2)])

variable [Nonempty E]

theorem effective_gain (hf : Both f) (hp : p ∈ laws E) (hi : Function.Injective (pair x y))
    (h : Path x y z a b) (hm : IsMaxOn (score x y) (laws E) p) :
    (3 * threeGain f (1/3) (1/3)) /
      (Fintype.card E * (pathDegree x z a * pathDegree y z b)^((2:ℝ)/3)) ≤
      fee f x y - score x y p := by
  let l := exp (-2 * score x y p)
  have hl : 0 < l := exp_pos _
  have hw (e : E) : weight x y p e = l := (optimizer_weights x y hp hm e).2
  have hw' (e : E) : weight y x p e = l := by
    rw [← hw e,weight,weight]
    ring
  have hz := (optimizer_weights x y hp hm z).1
  have hR : 0 < pathMass x p z a := lt_max_of_lt_left (hz.trans_le (le_marginal x hp z))
  have hS : 0 < pathMass y p z b := lt_max_of_lt_left (hz.trans_le (le_marginal y hp z))
  have hx := (path_degree x z a).1
  have hy := (path_degree y z b).1
  have hh := degree_cube (by positivity : 0 < (Fintype.card E:ℝ)) (mul_pos hx hy)
    hR hS hl (largest_mass (x:=x) (y:=y) hp hw) (by
      have he := mul_le_mul (path_cube (y:=y) x hp hl hw z a) (path_cube (y:=x) y hp hl hw' z b)
        (by positivity) (by positivity)
      linarith only [he])
  have hr := scaled_path hf hp hi h hl hw hz
  rw [gain_score _ _ _ hi] at hr
  have ht : 0 ≤ threeGain f (1/3) (1/3) :=
    gain_nonneg hf _ _ (three_law (by norm_num) (by norm_num) (by norm_num))
  apply le_trans _ (sub_le_sub (typePrice_le_fee hf.1.1 hf.1.2 x y hp) le_rfl)
  apply le_trans _ hr
  rw [div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hh ht]

theorem polynomial_gap (hf : Both f) (hp : p ∈ laws E) (hi : Function.Injective (pair x y))
    (h : Path x y z a b) (hm : IsMaxOn (score x y) (laws E) p) :
    (3 * threeGain f (1/3) (1/3)) / ((Fintype.card E : ℝ)^((7:ℝ)/3)) ≤
      fee f x y - score x y p := by
  obtain ⟨hx,hu⟩ := path_degree x z a
  obtain ⟨hy,hv⟩ := path_degree y z b
  apply le_trans _ (effective_gain hf hp hi h hm)
  have ht : 0 ≤ threeGain f (1/3) (1/3) :=
    gain_nonneg hf _ _ (three_law (by norm_num) (by norm_num) (by norm_num))
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  have he := Real.rpow_le_rpow (mul_pos hx hy).le (mul_le_mul hu hv hy.le (by positivity))
    (show (0:ℝ) ≤ 2/3 by norm_num)
  apply le_trans (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (Fintype.card E:ℝ)))
  rw [← pow_two,← Real.rpow_natCast_mul (by positivity),show (7:ℝ)/3 = 1 + 2 * (2/3) by norm_num,
    Real.rpow_add (by positivity),Real.rpow_one]
  norm_num

end ATG.Graphs
