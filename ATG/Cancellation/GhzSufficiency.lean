module

public import ATG.Cancellation.GhzRelations
public import ATG.Cancellation.GhzRoute
public import ATG.Cancellation.GhzScaled

/-! A simultaneous degeneration built on the free space of label coefficients. -/

@[expose] public section
noncomputable section
namespace ATG.Cancellation.GHZ

open Module Submodule

variable {I J K V : Type} [AddCommGroup V] [Module ℂ V]

open Filter
open scoped Topology

variable {b : I → J × Fin 3} {t : I → K} {X Y : I → V}

/-- The projection to the selected part in each block. -/
def project (b : I → J × Fin 3) (p : J → Fin 3) : Module.End ℂ (I → ℂ) :=
  LinearMap.pi fun i => if (b i).2 = p (b i).1 then LinearMap.proj (R := ℂ) (φ := fun _ : I => ℂ) i else 0

/-- On the next part add one fixed coordinate from the selected part.
On the remaining part change sign. -/
def adjust (b : I → J × Fin 3) (p : J → Fin 3) (r : J → I) : Module.End ℂ (I → ℂ) :=
  LinearMap.pi fun i => if (b i).2 = p (b i).1 then 0
    else if (b i).2 = p (b i).1 + 1 then LinearMap.proj (R := ℂ) (φ := fun _ : I => ℂ) i + LinearMap.proj (R := ℂ) (φ := fun _ : I => ℂ) (r (b i).1)
    else -LinearMap.proj (R := ℂ) (φ := fun _ : I => ℂ) i

theorem adjust_eq (v : Fin 3 → ℂ) (hv : ∑ a, v a = 0) (p a : Fin 3) (ha : a ≠ p) :
    (if a = p + 1 then v a + v p else -v a) = v (p+1) + v p := by
  rw [Fin.sum_univ_three] at hv
  fin_cases p <;> fin_cases a <;> simp_all <;> linear_combination -hv

theorem project_single [DecidableEq I] (b : I → J × Fin 3) (p : J → Fin 3) (i : I) :
    project b p (Pi.single i 1) =
      if (b i).2 = p (b i).1 then Pi.single i 1 else 0 := by
  funext j
  by_cases h : j = i
  · subst j
    simp only [project,LinearMap.pi_apply]
    split <;> rfl
  · simp only [project,LinearMap.pi_apply]
    split_ifs <;> simp [h]

theorem adjust_single [DecidableEq I] (b : I → J × Fin 3) (p : J → Fin 3) (r : J → I)
    (hr : ∀ j, b (r j) = (j,p j)) (i : I) (hi : (b i).2 ≠ p (b i).1) :
    adjust b p r (Pi.single i 1) =
      if (b i).2 = p (b i).1 + 1 then Pi.single i 1 else -(Pi.single i 1) := by
  have hn (j : J) : r j ≠ i := fun e => hi (by rw [← e,hr])
  funext j
  by_cases h : j = i
  · subst j
    simp only [adjust,LinearMap.pi_apply,ite_eq_right hi]
    split <;> simp [hn]
  · simp only [adjust,LinearMap.pi_apply]
    split_ifs <;> simp [hn,h]

variable [Fintype I]

theorem Circuits.reindex (hy : Circuits Y t) (σ : Equiv.Perm I) (u : I → J)
    (e : J ≃ K) (he : ∀ i, t (σ i) = e (u i)) : Circuits (Y ∘ σ) u := by
  intro c
  have eq : combine (Y ∘ σ) c = combine Y (c ∘ σ.symm) := by
    change _ = ∑ i, c (σ.symm i) • Y i
    rw [← Equiv.sum_comp σ]
    simp [combine]
  rw [eq,hy]
  constructor
  · rintro ⟨d,hd⟩
    exact ⟨d ∘ e,fun i => by simpa [he] using hd (σ i)⟩
  · rintro ⟨d,hd⟩
    refine ⟨d ∘ e.symm, fun i => ?_⟩
    obtain ⟨k,rfl⟩ := σ.surjective i
    simp [he,hd]

theorem split_maps (hx : Blocks X b) (hs : span ℂ (Set.range X) = ⊤)
    (p : J → Fin 3) (r : J → I) (hr : ∀ j, b (r j) = (j,p j))
    (hy : Circuits Y (route b p)) :
    ∃ A B : Module.End ℂ V, (∀ c, A (combine X c) = combine Y (project b p c)) ∧
      ∀ c, B (combine X c) = combine Y (adjust b p r c) := by
  have hA (c : I → ℂ) (hc : combine X c = 0) : combine Y (project b p c) = 0 := by
    obtain ⟨d,_,he⟩ := (hx _).mp hc
    refine (hy _).mpr ⟨fun j => if j.2 then d j.1 (p j.1) else 0,fun i => ?_⟩
    simp only [route,project,LinearMap.pi_apply,decide_eq_true_eq]
    split <;> simp_all
  have hB (c : I → ℂ) (hc : combine X c = 0) : combine Y (adjust b p r c) = 0 := by
    obtain ⟨d,hd,he⟩ := (hx _).mp hc
    refine (hy _).mpr ⟨fun j => if j.2 then 0 else d j.1 (p j.1+1) + d j.1 (p j.1),?_
      ⟩
    intro i
    simp only [route,adjust,LinearMap.pi_apply,decide_eq_true_eq]
    split
    · rfl
    · rename_i ha
      have eq := adjust_eq _ (hd (b i).1) _ _ ha
      split <;> simp_all
  obtain ⟨A,hA'⟩ := descend hs ((combine Y).comp (project b p)) hA
  obtain ⟨B,hB'⟩ := descend hs ((combine Y).comp (adjust b p r)) hB
  exact ⟨A,B,hA',hB'⟩

theorem deg_of_packing (hx : Blocks X b) (hy : Circuits Y t)
    (hs : span ℂ (Set.range X) = ⊤) (hb : Function.Surjective b)
    (h : Packing (fun j a => count b (j,a)) (count t)) :
    Degenerates (labelled X) (labelled Y) := by
  classical
  obtain ⟨p,e,σ,he⟩ := (route_iff b t).mp h
  choose r hr using fun j => hb (j,p j)
  obtain ⟨A,B,hA,hB⟩ := split_maps hx hs p r hr (hy.reindex σ _ e he)
  let t' (n : ℕ) : ℂ := ((n : ℝ) + 1 : ℝ)
  have hn (n : ℕ) : t' n ≠ 0 := by
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  have ht : Tendsto (fun n => (t' n)⁻¹) atTop (𝓝 0) := by
    have h' : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    simpa [t',Function.comp_def] using (Complex.continuous_ofReal.tendsto _).comp h'
  refine degenerates_of_scaled σ (fun n => t' n • A + B)
    (fun n i => if (b i).2 = p (b i).1 then (t' n)⁻¹
      else if (b i).2 = p (b i).1 + 1 then 1 else -1) ?_
  intro i l
  have ha := hA (Pi.single i 1)
  rw [combine_single,project_single] at ha
  by_cases h : (b i).2 = p (b i).1
  · rw [ite_eq_left h,combine_single] at ha
    have hh := tendsto_const_nhds (x := l (Y (σ i))) |>.add (ht.mul_const (l (B (X i))))
    simpa [h,ha,smul_add,smul_smul,hn] using hh
  · rw [ite_eq_right h,map_zero] at ha
    have hh := hB (Pi.single i 1)
    rw [combine_single, adjust_single b p r hr i h] at hh
    by_cases h' : (b i).2 = p (b i).1 + 1 <;>
      simp [h',combine_single] at hh <;> simp [h,h',ha,hh]

end ATG.Cancellation.GHZ
