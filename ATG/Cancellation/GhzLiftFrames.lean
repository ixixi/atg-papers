module

public import ATG.Cancellation.GhzSequence
public import ATG.Cancellation.GhzLift
public import ATG.Cancellation.GhzMarkImage

/-! Simultaneous convergence on the output spaces attached to all labels. -/

@[expose] public section
noncomputable section
namespace ATG.Cancellation.Moving

open Module Filter
open scoped Topology TensorProduct

variable {I V A B C : Type} [Fintype I] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup C] [Module ℂ C] [FiniteDimensional ℂ C]

theorem extend_values {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    {R : A →ₗ[ℂ] B →ₗ[ℂ] C} (hR : Concise R) (x y : V) (f : ℕ → End ℂ (V ⊗[ℂ] C))
    (h : ∀ a b, ∃ u : ℕ → C, ∀ l : Dual ℂ (V ⊗[ℂ] C),
      Tendsto (fun n => l (f n (x ⊗ₜ[ℂ] u n))) atTop (𝓝 (l (y ⊗ₜ[ℂ] R a b)))) :
    ∃ g : ℕ → End ℂ C, ∀ c (l : Dual ℂ (V ⊗[ℂ] C)),
      Tendsto (fun n => l (f n (x ⊗ₜ[ℂ] g n c))) atTop (𝓝 (l (y ⊗ₜ[ℂ] c))) := by
  have aux (c : C) : ∃ u : ℕ → C, ∀ l : Dual ℂ (V ⊗[ℂ] C),
      Tendsto (fun n => l (f n (x ⊗ₜ[ℂ] u n))) atTop (𝓝 (l (y ⊗ₜ[ℂ] c))) := by
    have hc : c ∈ thirdSupport R LinearMap.id := by rw [hR.2.2]; exact Submodule.mem_top
    induction hc using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨a,b,rfl⟩ := hz
      exact h a b
    | zero => exact ⟨0,fun l => by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨u,hu⟩ := ha
      obtain ⟨v,hv⟩ := hb
      exact ⟨u+v,fun l => by simpa [TensorProduct.tmul_add] using (hu l).add (hv l)⟩
    | smul t c _ hh =>
      obtain ⟨u,hu⟩ := hh
      exact ⟨t • u,fun l => by simpa [TensorProduct.tmul_smul] using (hu l).const_smul t⟩
  let d := Module.finBasis ℂ C
  choose u hu using fun i => aux (d i)
  let g (n : ℕ) : End ℂ C := d.constr ℂ (fun i => u i n)
  refine ⟨g,fun c l => ?_⟩
  have ht := tendsto_finsetSum Finset.univ (fun i _ => (hu i l).const_smul ((d.repr c) i))
  rw [← d.sum_repr c]
  simpa only [map_sum,map_smul,TensorProduct.tmul_sum,TensorProduct.tmul_smul,g,Basis.constr_basis] using ht

variable [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A] [Nontrivial A]
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B] [FiniteDimensional ℂ V]
  {X Y : I → V} {R : A →ₗ[ℂ] B →ₗ[ℂ] C}

set_option maxHeartbeats 600000 in
theorem frames (hx : Simple X) (hy : Simple Y) (hR : Concise R)
    (hC : ∀ u, CentralProj R u → u = 0 ∨ u = LinearMap.id)
    (h : Degenerates (mixed X R) (mixed Y R)) :
    ∃ (σ : Equiv.Perm I) (f : ℕ → End ℂ (V ⊗[ℂ] C)) (g : ℕ → I → End ℂ C),
      ∀ i c (l : Dual ℂ (V ⊗[ℂ] C)), Tendsto (fun n => l (f n (X i ⊗ₜ[ℂ] g n i c)))
        atTop (𝓝 (l (Y (σ i) ⊗ₜ[ℂ] c))) := by
  classical
  obtain ⟨T,he,ht,hl⟩ := weak_sequence h
  obtain ⟨z,hz,hc,hi,hev⟩ := lift_marks hx hy hR T ht he
  have hf : ∃ᶠ n in atTop, ∃ (σ : Equiv.Perm I) (f : End ℂ (V ⊗[ℂ] C)), ∀ i a b,
      ∃ w, f (X i ⊗ₜ[ℂ] w) = T n ((z n (σ i)).1 a) b :=
    (hev.mono fun n hn => marked_image hx hR hC (T n) (he n) (z n) (hc n) (hi n) hn.1 hn.2).frequently
  obtain ⟨σ,hσ⟩ := frequently_exists.mp hf
  obtain ⟨φ,hφ,hf⟩ := extraction_of_frequently_atTop hσ
  choose f hf' using hf
  have aux (i : I) (a : A) (b : B) : ∃ u : ℕ → C, ∀ l : Dual ℂ (V ⊗[ℂ] C),
      Tendsto (fun n => l (f n (X i ⊗ₜ[ℂ] u n))) atTop (𝓝 (l (Y (σ i) ⊗ₜ[ℂ] R a b))) := by
    let a' : I → A := fun _ => a
    let b' : I → B := fun _ => b
    choose u hu using fun n => hf' n i a' b'
    have ha : Continuous (fun p : Pair (I → A) (I → B) => p.1 a') :=
      continuous_fst.clm_apply continuous_const
    refine ⟨u,fun l => ?_⟩
    simp_rw [hu]
    have hh := hl φ hφ _ _ b' l ((ha.tendsto _).comp ((hz (σ i)).comp hφ.tendsto_atTop))
    change Tendsto _ _ (𝓝 (l (mixed Y R (Pi.single (σ i) a) b'))) at hh
    rw [mixed_single_left] at hh
    exact hh
  choose g hg using fun i => extend_values hR (X i) (Y (σ i)) f (aux i)
  exact ⟨σ,f,fun n i => g i n,hg⟩

end ATG.Cancellation.Moving
