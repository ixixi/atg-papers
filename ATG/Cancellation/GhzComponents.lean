module

public import ATG.Cancellation.GhzRelations

/-! Components read off from relations, including the empty configuration. -/

@[expose] public section
noncomputable section
namespace ATG.Cancellation.GHZ

open Module Submodule

variable {I J K V : Type} [AddCommGroup V] [Module ℂ V]

variable [Fintype I] {X Y : I → V} {b : I → J × Fin 3} {t : I → K}

theorem multiplier_iff (hs : span ℂ (Set.range X) = ⊤) (w : I → ℂ) :
    w ∈ lineAlgebra X ↔ ∀ c, combine X c = 0 → combine X (w*c) = 0 := by
  classical
  constructor
  · rintro ⟨f,hf⟩ c hc
    have he := congrArg f hc
    simpa [combine,map_sum,hf,smul_smul,mul_comm] using he
  · intro hw
    let g := (combine X).comp (LinearMap.pi fun i => w i •
      (LinearMap.proj (R := ℂ) (φ := fun _ : I => ℂ) i))
    obtain ⟨f,hf⟩ := descend hs g hw
    refine ⟨f,fun i => ?_⟩
    have eq : w * Pi.single i 1 = w i • Pi.single i (1 : ℂ) := by
      funext j
      by_cases e : j = i <;> simp [e]
    have h := hf (Pi.single i 1)
    change f (combine X _) = combine X (w * Pi.single i 1) at h
    rwa [eq,map_smul,combine_single] at h

theorem Circuits.components [Fintype K] (h : Circuits Y t) (ht : Function.Surjective t)
    (hs : span ℂ (Set.range Y) = ⊤) : finrank ℂ (lineAlgebra Y) = Fintype.card K := by
  have e : lineAlgebra Y = (pull t).range := by
    ext w
    rw [multiplier_iff hs]
    constructor
    · intro hw
      obtain ⟨d,hd⟩ := (h _).mp (hw 1 ((h _).mpr ⟨1,fun _ => rfl⟩))
      exact ⟨d,funext fun i => (show d (t i) = w i by simpa using (hd i).symm)⟩
    · rintro ⟨u,rfl⟩ c hc
      obtain ⟨v,hv⟩ := (h _).mp hc
      exact (h _).mpr ⟨u*v,fun i => by rw [Pi.mul_apply,hv]; rfl⟩
  rw [e,LinearMap.finrank_range_of_inj (pull_injective ht),finrank_pi]

theorem triple_constant (w : Fin 3 → ℂ)
    (h : ∀ d : Fin 3 → ℂ, ∑ a, d a = 0 → ∑ a, w a * d a = 0)
    (a : Fin 3) : w a = w 2 := by
  have h0 := h (fun i => if i = 0 then 1 else if i = 2 then -1 else 0) (by
    simp [Fin.sum_univ_three])
  have h1 := h (fun i => if i = 1 then 1 else if i = 2 then -1 else 0) (by
    simp [Fin.sum_univ_three])
  simp [Fin.sum_univ_three, ← sub_eq_add_neg] at h0 h1
  fin_cases a
  · exact sub_eq_zero.mp h0
  · exact sub_eq_zero.mp h1
  · rfl

theorem Blocks.components [Fintype J] (h : Blocks X b) (hb : Function.Surjective b)
    (hs : span ℂ (Set.range X) = ⊤) : finrank ℂ (lineAlgebra X) = Fintype.card J := by
  choose r hr using hb
  let t := fun i => (b i).1
  have ht : Function.Surjective t := fun j => ⟨r (j,0),by simp [t,hr]⟩
  have e : lineAlgebra X = (pull t).range := by
    ext w
    rw [multiplier_iff hs]
    constructor
    · intro hw
      have hh (d : Fin 3 → ℂ) (hd : ∑ a, d a = 0) :
          ∃ v : J → Fin 3 → ℂ, (∀ j, ∑ a, v j a = 0) ∧
            ∀ i, w i * d (b i).2 = v (b i).1 (b i).2 :=
        (h _).mp (hw (fun i => d (b i).2) ((h _).mpr ⟨fun _ => d, fun _ => hd,fun _ => rfl⟩))
      have hw' (j : J) (d : Fin 3 → ℂ) (hd : ∑ a, d a = 0) :
          ∑ a, w (r (j,a)) * d a = 0 := by
        obtain ⟨v,hv,he⟩ := hh d hd
        rw [← hv j]
        apply Finset.sum_congr rfl
        intro a _
        simpa [hr] using he (r (j,a))
      refine ⟨fun j => w (r (j,2)),funext fun i => ?_⟩
      let u : Fin 3 → ℂ := fun a => if a = 2 then -(1+1) else 1
      have hn : u (b i).2 ≠ 0 := by unfold u; split <;> norm_num
      obtain ⟨v,hv,he⟩ := hh u (by simp [u,Fin.sum_univ_three])
      change w (r ((b i).1,2)) = w i
      rw [← triple_constant (fun a => w (r ((b i).1,a))) (hw' (b i).1) (b i).2]
      apply mul_right_cancel₀ hn
      rw [he i]
      simpa [hr] using he (r (b i))
    · rintro ⟨u,rfl⟩ c hc
      obtain ⟨d,hd,he⟩ := (h _).mp hc
      refine (h _).mpr ⟨fun j a => u j * d j a, fun j => ?_, fun i => ?_⟩
      · simp [← Finset.mul_sum,hd]
      · rw [Pi.mul_apply,he]
        rfl
  rw [e,LinearMap.finrank_range_of_inj (pull_injective ht),finrank_pi]

end ATG.Cancellation.GHZ
