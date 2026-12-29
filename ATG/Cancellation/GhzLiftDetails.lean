module

public import ATG.Cancellation.GhzBoundary
public import ATG.Cancellation.DegSupport

/-! Recovering the actual moving input blocks, with a fixed permutation of labels. -/

@[expose] public section
noncomputable section
namespace ATG.Cancellation

open Module Filter
open scoped Topology

variable {E T : Type} [AddCommGroup E] [Module ℂ E]
  [NormedAddCommGroup T] [NormedSpace ℂ T] [FiniteDimensional ℂ T]

/-- The same sequence is tested in any chosen finite-dimensional normed model. -/
theorem FrameLimit.iff_tendsto (e : E ≃ₗ[ℂ] T) {u : ℕ → E} {x : E} :
    FrameLimit u x ↔ Tendsto (fun n => e (u n)) atTop (𝓝 (e x)) := by
  refine ⟨fun h => (h.map e.toLinearMap).tendsto, fun h l => ?_⟩
  have hc : Continuous (fun y => l (e.symm y)) :=
    (l.comp e.symm.toLinearMap).continuous_of_finiteDimensional
  simpa only [Function.comp_def,LinearEquiv.symm_apply_apply] using (hc.tendsto (e x)).comp h

theorem degenerates_iff_tendsto {A B C : Type} [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B] [AddCommGroup C] [Module ℂ C]
    {R S : A →ₗ[ℂ] B →ₗ[ℂ] C} (e : (A →ₗ[ℂ] B →ₗ[ℂ] C) ≃ₗ[ℂ] T) :
    Degenerates R S ↔ ∃ g : ℕ → Changes A B C,
      Tendsto (fun n => e (imageBy R (g n))) atTop (𝓝 (e S)) := by
  exact exists_congr fun g => FrameLimit.iff_tendsto e (u := fun n => imageBy R (g n)) (x := S)

theorem labelled_scaled_tendsto_iff {I : Type} [Fintype I] [FiniteDimensional ℂ E]
    {X Y : I → E} (hy : ∀ i, Y i ≠ 0) (e : E ≃ₗ[ℂ] T) :
    Degenerates (labelled X) (labelled Y) ↔
      ∃ (σ : Equiv.Perm I) (f : ℕ → End ℂ E) (c : ℕ → I → ℂ),
        (∀ i, Tendsto (fun n => e (c n i • f n (X i))) atTop (𝓝 (e (Y (σ i))))) ∧
        ∀ s : Set I, finrank ℂ (Submodule.span ℂ (Set.range (fun i : s => Y (σ i)))) ≤
          finrank ℂ (Submodule.span ℂ (Set.range (fun i : s => X i))) := by
  rw [labelled_degenerates_iff hy]
  constructor
  · rintro ⟨σ,f,c,h⟩
    exact ⟨σ,f,c,fun i => (FrameLimit.iff_tendsto e).mp (h i),rank_le_of_scaled σ f c h⟩
  · rintro ⟨σ,f,c,h,_⟩
    exact ⟨σ,f,c,fun i => (FrameLimit.iff_tendsto e).mpr (h i)⟩

end ATG.Cancellation

namespace ATG.Cancellation.Moving

open Module Filter
open scoped Topology TensorProduct

section Projections

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {s : ℕ → Submodule ℂ E} {t : Submodule ℂ E}

theorem Upper.projection_norm (h : Upper s t) (p : E →ₗ[ℂ] t) (hp : ∀ u : t, p u = u) :
    Tendsto (fun n => ‖LinearMap.toContinuousLinearMap
      ((LinearMap.id - t.subtype.comp p).comp (s n).subtype)‖) atTop (𝓝 0) := by
  let q := LinearMap.id - t.subtype.comp p
  have hq : ∀ u ∈ t, q u = 0 :=
    fun u hu => sub_eq_zero.mpr (congrArg t.subtype (hp ⟨u,hu⟩)).symm
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [h.estimate q hq (ε/2) (half_pos hε)] with n hn
  rw [dist_zero_right,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  apply ContinuousLinearMap.opNorm_le_bound _ (half_pos hε).le
  intro x
  exact hn x x.property

theorem Upper.projection_inverse (h : Upper s t) (hd : ∀ n, finrank ℂ (s n) = finrank ℂ t)
    (p : E →ₗ[ℂ] t) (hp : ∀ u : t, p u = u) :
    ∀ᶠ n in atTop, ∃ e : s n ≃ₗ[ℂ] t, e.toLinearMap = p.comp (s n).subtype ∧
      ‖LinearMap.toContinuousLinearMap e.symm.toLinearMap‖ ≤ 2 := by
  let q := LinearMap.id - t.subtype.comp p
  have hq : ∀ u ∈ t, q u = 0 :=
    fun u hu => sub_eq_zero.mpr (congrArg t.subtype (hp ⟨u,hu⟩)).symm
  filter_upwards [h.estimate q hq (1/2) (by norm_num)] with n hn
  let f := p.comp (s n).subtype
  have hb (x : s n) : ‖x.val‖ ≤ 2 * ‖(f x).val‖ := by
    have hj := hn x x.property
    change ‖x.val - (f x).val‖ ≤ 1 / 2 * ‖x.val‖ at hj
    linarith [norm_sub_norm_le x.val (f x).val]
  have hi : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro x hx
    have hh := hb x
    rw [hx] at hh
    change ‖x.val‖ ≤ 2 * ‖(0 : E)‖ at hh
    rw [norm_zero,mul_zero] at hh
    exact Subtype.ext (norm_eq_zero.mp (le_antisymm hh (norm_nonneg _)))
  let e := LinearEquiv.ofBijective f
    ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (hd n) (f := f)).mp hi⟩
  refine ⟨e,rfl,ContinuousLinearMap.opNorm_le_bound _ (by norm_num) (fun x => ?_)⟩
  have he := hb (e.symm x)
  rw [show f (e.symm x) = x from e.apply_symm_apply x] at he
  exact he

end Projections

theorem stable_correction {E : Type} [NormedRing E] [NormedAlgebra ℂ E]
    (s : Submodule ℂ E) (hs : ∀ x ∈ s, step x ∈ s) (p x y : E)
    (K δ : ℝ) (hK : 0 < K)
    (hδ : ∀ v, dist v p < δ → ‖v + v - 1‖ ≤ K / 2 ∧ ‖4 * err v - 3‖ * ‖err v‖ ≤ 1 / 2)
    (hnear : K * ‖err x‖ + dist x p < δ)
    (hy : y ∈ s ∧ dist y x + K * ‖err y‖ ≤ K * ‖err x‖) :
    dist y p < δ ∧ dist (step y) y ≤ K / 2 * ‖err y‖ ∧
      ‖err (step y)‖ ≤ 1 / 2 * ‖err y‖ ∧
      step y ∈ s ∧ dist (step y) x + K * ‖err (step y)‖ ≤ K * ‖err x‖ := by
  have hdist := le_trans (le_add_of_nonneg_right (mul_nonneg hK.le (norm_nonneg _))) hy.2
  have hv := lt_of_le_of_lt (dist_triangle y x p)
    (lt_of_le_of_lt (add_le_add_left hdist _) hnear)
  obtain ⟨h1,h2⟩ := hδ y hv
  have hd : dist (step y) y ≤ K / 2 * ‖err y‖ := by
    rw [dist_eq_norm,step,sub_right_comm,sub_self,zero_sub,norm_neg]
    exact le_trans (norm_mul_le _ _) (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
  have he : ‖err (step y)‖ ≤ 1 / 2 * ‖err y‖ := by
    rw [err_step]
    exact le_trans (norm_mul_le _ _) (mul_le_mul_of_nonneg_right
      (le_trans (norm_mul_le _ _) h2) (norm_nonneg _))
  refine ⟨hv,hd,he,hs y hy.1,le_trans ?_ hy.2⟩
  linarith [dist_triangle (step y) y x, mul_le_mul_of_nonneg_left he hK.le]

theorem basis_from_values {A B C : Type} [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B] [AddCommGroup C] [Module ℂ C] [FiniteDimensional ℂ C]
    {R : A →ₗ[ℂ] B →ₗ[ℂ] C} (hR : Concise R) :
    ∃ (D : Type) (_ : Fintype D) (d : Basis D ℂ C) (a : D → A) (b : D → B),
      ∀ i, d i = R (a i) (b i) := by
  classical
  let t := fun x : A × B => R x.1 x.2
  obtain ⟨D,u,_,hs,hu⟩ := exists_linearIndependent' ℂ t
  have : Finite D := hu.finite
  let _ := Fintype.ofFinite D
  have hv : ⊤ ≤ Submodule.span ℂ (Set.range (t ∘ u)) := by
    rw [hs]
    change ⊤ ≤ Submodule.span ℂ (Set.range (fun x : A × B => R x.1 x.2))
    rw [← thirdSupport_eq,hR.2.2]
  exact ⟨D,inferInstance,Basis.mk hu hv,fun j => (u j).1,fun j => (u j).2,
    fun j => Basis.mk_apply hu hv j⟩

variable {I V A B C : Type} [Fintype I] [DecidableEq I]
  [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A]
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [AddCommGroup C] [Module ℂ C] [AddCommGroup V] [Module ℂ V]
  {X Y : I → V} {R : A →ₗ[ℂ] B →ₗ[ℂ] C}

local notation "P" => Pair (I → A) (I → B)
local notation "Z" => (I → A) →ₗ[ℂ] (I → B) →ₗ[ℂ] V ⊗[ℂ] C

theorem upper_of_limit {D : Type} [AddCommGroup D] [Module ℂ D] [FiniteDimensional ℂ D]
    {U : ℕ → A →ₗ[ℂ] B →ₗ[ℂ] D} {W : A →ₗ[ℂ] B →ₗ[ℂ] D} (ht : FrameLimit U W)
    (hd : ∀ n, finrank ℂ (adj (U n)) = finrank ℂ (adj W)) :
    Upper (fun n => center (U n)) (center W) := by
  let d := (Module.finBasis ℂ D).equivFun
  let : NormedAddCommGroup D := NormedAddCommGroup.induced D _ d d.injective
  let : NormedSpace ℂ D := NormedSpace.induced ℂ D _ d
  refine Converges.center_upper ?_ hd
  intro φ hφ a x b y ha hb
  have hU : FrameLimit (fun n => U (φ n)) W := fun l => (ht l).comp hφ.tendsto_atTop
  have hA : FrameLimit a x := fun l => (l.continuous_of_finiteDimensional.tendsto _).comp ha
  have hB : FrameLimit b y := fun l => (l.continuous_of_finiteDimensional.tendsto _).comp hb
  exact ((hU.eval hA).eval hB).tendsto

variable [Nontrivial A]

theorem lift_of_limit [FiniteDimensional ℂ V] [FiniteDimensional ℂ C]
    (hx : Simple X) (hy : Simple Y) (hR : Concise R)
    (T : ℕ → (Z)) (he : ∀ n, LocalEquiv (T n) (mixed X R)) (ht : FrameLimit T (mixed Y R)) :
    ∃ z : ℕ → I → P, (∀ i, Tendsto (fun n => z n i) atTop (𝓝 (mark i))) ∧
      (∀ n i, z n i ∈ center (T n)) ∧ (∀ n i, z n i * z n i = z n i) ∧
      (∀ᶠ n in atTop, (∀ i, (z n i).1 ≠ 0) ∧ (∀ i j, i ≠ j → z n i * z n j = 0)) := by
  apply lift_marks hx hy hR T (upper_of_limit ht)
  intro n
  obtain ⟨p,q,f,h⟩ := he n
  refine ⟨p.symm,q.symm,f.symm,fun a b => ?_⟩
  apply f.injective
  simp [h]

theorem marked_formula (hX : Simple X) (hR : Concise R)
    (hC : ∀ u, CentralProj R u → u = 0 ∨ u = LinearMap.id)
    (T : (I → A) →ₗ[ℂ] (I → B) →ₗ[ℂ] V ⊗[ℂ] C)
    (ht : LocalEquiv (mixed X R) T)
    (z : I → P) (hz : ∀ i, z i ∈ center T) (he : ∀ i, z i * z i = z i)
    (hn : ∀ i, (z i).1 ≠ 0) (ho : ∀ i j, i ≠ j → z i * z j = 0) :
    ∃ (σ : Equiv.Perm I) (p : (I → A) ≃ₗ[ℂ] (I → A)) (q : (I → B) ≃ₗ[ℂ] (I → B))
      (f : (V ⊗[ℂ] C) ≃ₗ[ℂ] (V ⊗[ℂ] C)),
      (∀ a b, T a b = f (mixed X R (p a) (q b))) ∧
      (∀ i a, (z (σ i)).1 a = p.symm (Pi.single i (p a i))) ∧
      ∀ i a b, f (X i ⊗ₜ[ℂ] R (p a i) (q b i)) = T ((z (σ i)).1 a) b := by
  obtain ⟨α,β,γ,hγ⟩ := ht
  let d := conjugate α β
  let p (i : I) := d.symm (z i)
  have hd (i : I) : conjugate α β (p i) = z i := d.apply_symm_apply _
  have hp (i : I) : p i ∈ center (mixed X R) :=
    (conjugate_center hγ _).mp (by rw [hd]; exact hz i)
  have hsq (i : I) : p i * p i = p i := by
    apply (conjugate α β).injective
    rw [conjugate_mul, hd, he]
  have hor (i j : I) (h : i ≠ j) : p i * p j = 0 := by
    apply (conjugate α β).injective
    rw [conjugate_mul, hd, hd, map_zero,ho i j h]
  have hne (i : I) : (p i).1 ≠ 0 := by
    intro hh
    apply hn i
    rw [← hd]
    apply ContinuousLinearMap.ext
    intro a
    change α ((p i).1 (α.symm a)) = 0
    simp [hh]
  obtain ⟨σ,hσ⟩ := matching hX hR hC p hp hsq hne hor
  have hu (i : I) (a : I → A) : (z (σ i)).1 a = α (Pi.single i (α.symm a i)) := by
    rw [← hd]
    change α ((p (σ i)).1 (α.symm a)) = _
    rw [hσ]
    rfl
  refine ⟨σ,α.symm,β.symm,γ,fun a b => ?_,hu,fun i a b => ?_⟩
  · rw [hγ,α.apply_symm_apply,β.apply_symm_apply]
  · rw [hu,← mixed_single_left X R i (α.symm a i) (β.symm b),hγ,β.apply_symm_apply]

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ C]

local notation "P₁" => (I → A) ≃ₗ[ℂ] (I → A)
local notation "P₂" => (I → B) ≃ₗ[ℂ] (I → B)
local notation "P₃" => (V ⊗[ℂ] C) ≃ₗ[ℂ] (V ⊗[ℂ] C)

set_option maxHeartbeats 800000 in
theorem block_limits (hx : Simple X) (hy : Simple Y) (hR : Concise R)
    (hC : ∀ u, CentralProj R u → u = 0 ∨ u = LinearMap.id)
    (h : Degenerates (mixed X R) (mixed Y R)) :
    ∃ (σ : Equiv.Perm I) (p : ℕ → (P₁)) (q : ℕ → (P₂)) (f : ℕ → (P₃)) (u : ℕ → I → (P)),
      FrameLimit (fun n => imageBy (mixed X R)
        ((p n).toLinearMap,(q n).toLinearMap,(f n).toLinearMap)) (mixed Y R) ∧
      (∀ n i a, (u n i).1 a = (p n).symm (Pi.single i (p n a i))) ∧
      (∀ i, Tendsto (fun n => u n i) atTop (𝓝 (mark (σ i)))) ∧
      ∀ i a b, FrameLimit (fun n => f n (X i ⊗ₜ[ℂ]
        R (p n (Pi.single (σ i) a) i) (q n (Pi.single (σ i) b) i))) (Y (σ i) ⊗ₜ[ℂ] R a b) := by
  classical
  obtain ⟨T,he,ht,hl⟩ := weak_sequence h
  obtain ⟨z,hz,hc,hi,hev⟩ := lift_marks hx hy hR T ht he
  have hf : ∃ᶠ n in atTop, ∃ (σ : Equiv.Perm I) (p : P₁) (q : P₂) (f : P₃),
      (∀ a b, T n a b = f (mixed X R (p a) (q b))) ∧
      (∀ i a, (z n (σ i)).1 a = p.symm (Pi.single i (p a i))) ∧
      ∀ i a b, f (X i ⊗ₜ[ℂ] R (p a i) (q b i)) = T n ((z n (σ i)).1 a) b :=
    (hev.mono fun n hn => marked_formula hx hR hC (T n) (he n) (z n) (hc n) (hi n)
      hn.1 hn.2).frequently
  obtain ⟨σ,hσ⟩ := frequently_exists.mp hf
  obtain ⟨φ,hφ,hf⟩ := extraction_of_frequently_atTop hσ
  choose p q f hab hp heq using hf
  refine ⟨σ,p,q,f,fun n i => z (φ n) (σ i),?_,hp,
    fun i => (hz (σ i)).comp hφ.tendsto_atTop,?_⟩
  · apply FrameLimit.pointwise
    intro a
    apply FrameLimit.pointwise
    intro b l
    change Tendsto (fun n => l (f n (mixed X R (p n a) (q n b)))) atTop (𝓝 (l (mixed Y R a b)))
    simp_rw [← hab]
    exact hl φ hφ _ a b l tendsto_const_nhds
  intro i a b l
  let a' : I → A := Pi.single (σ i) a
  let b' : I → B := Pi.single (σ i) b
  have ha : Continuous (fun r : P => r.1 a') := continuous_fst.clm_apply continuous_const
  have ha' := (ha.tendsto _).comp ((hz (σ i)).comp hφ.tendsto_atTop)
  have hh := hl φ hφ _ _ b' l ha'
  change Tendsto _ _ (𝓝 (l (mixed Y R (Pi.single (σ i) (a' (σ i))) b'))) at hh
  rw [mixed_single_left] at hh
  simp only [a',b',Pi.single_eq_same] at hh
  simp_rw [heq]
  exact hh

set_option maxHeartbeats 600000 in
theorem block_frames (hx : Simple X) (hy : Simple Y) (hR : Concise R)
    (hC : ∀ u, CentralProj R u → u = 0 ∨ u = LinearMap.id)
    (h : Degenerates (mixed X R) (mixed Y R)) :
    ∃ (σ : Equiv.Perm I) (p : ℕ → (P₁)) (q : ℕ → (P₂)) (f : ℕ → (P₃))
      (D : Type) (_ : Fintype D) (d : Basis D ℂ C) (a : D → A) (b : D → B)
      (g : ℕ → I → End ℂ C),
      (∀ j, d j = R (a j) (b j)) ∧
      (∀ n i j, g n i (d j) = R (p n (Pi.single (σ i) (a j)) i)
        (q n (Pi.single (σ i) (b j)) i)) ∧
      ∀ i c, FrameLimit (fun n => f n (X i ⊗ₜ[ℂ] g n i c)) (Y (σ i) ⊗ₜ[ℂ] c) := by
  classical
  obtain ⟨σ,p,q,f,_,_,_,_,hlim⟩ := block_limits hx hy hR hC h
  obtain ⟨D,hD,d,a,b,hd⟩ := basis_from_values hR
  let _ : Fintype D := hD
  let w (n : ℕ) (i : I) (j : D) :=
    R (p n (Pi.single (σ i) (a j)) i) (q n (Pi.single (σ i) (b j)) i)
  let g (n : ℕ) (i : I) := d.constr ℂ (w n i)
  refine ⟨σ,p,q,f,D,hD,d,a,b,g,hd,fun n i j => by simp [g,w],?_⟩
  intro i c l
  have hh (j : D) : Tendsto (fun n => l (f n (X i ⊗ₜ[ℂ] w n i j))) atTop
      (𝓝 (l (Y (σ i) ⊗ₜ[ℂ] d j))) := by
    rw [hd]
    exact hlim i (a j) (b j) l
  have ht := tendsto_finsetSum Finset.univ (fun j _ => (hh j).const_smul ((d.repr c) j))
  rw [← d.sum_repr c]
  simpa only [map_sum,map_smul,TensorProduct.tmul_sum,TensorProduct.tmul_smul,
    g,Basis.constr_basis] using ht

end ATG.Cancellation.Moving
