module

public import ATG.Cancellation.GhzConjugate

/-! When the catalyst has no proper central projection, a full collection of
orthogonal central projections on the record singles out its labels. -/

@[expose] public section
noncomputable section
namespace ATG.Cancellation.Moving

open Module Filter
open scoped TensorProduct Topology

variable {I V A B C : Type} [Fintype I] [DecidableEq I]
  [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A]
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [AddCommGroup C] [Module ℂ C] [AddCommGroup V] [Module ℂ V]
  {X : I → V} {R : A →ₗ[ℂ] B →ₗ[ℂ] C}
local notation "P" => Pair (I → A) (I → B)

def mark (i : I) : P := (LinearMap.toContinuousLinearMap (placeAt i LinearMap.id),
  LinearMap.toContinuousLinearMap (placeAt i LinearMap.id))

theorem mark_squared (i : I) : (mark i : P) * mark i = mark i := by
  apply Prod.ext
  · apply ContinuousLinearMap.ext; intro a
    change Pi.single (M := fun _ : I => A) i (Pi.single (M := fun _ : I => A) i (a i) i) = Pi.single (M := fun _ : I => A) i (a i)
    rw [Pi.single_eq_same]
  · apply ContinuousLinearMap.ext; intro b
    change Pi.single (M := fun _ : I => B) i (Pi.single (M := fun _ : I => B) i (b i) i) = Pi.single (M := fun _ : I => B) i (b i)
    rw [Pi.single_eq_same]

theorem mark_orthogonal {i j : I} (hij : i ≠ j) : (mark i : P) * mark j = 0 := by
  apply Prod.ext
  · apply ContinuousLinearMap.ext; intro a
    change Pi.single (M := fun _ : I => A) i (Pi.single (M := fun _ : I => A) j (a j) i) = 0
    simp [Pi.single_eq_of_ne hij]
  · apply ContinuousLinearMap.ext; intro b
    change Pi.single (M := fun _ : I => B) i (Pi.single (M := fun _ : I => B) j (b j) i) = 0
    simp [Pi.single_eq_of_ne hij]

theorem mark_ne_zero [Nontrivial A] (i : I) : (mark i : P).1 ≠ 0 := by
  obtain ⟨a,ha⟩ := exists_ne (0 : A)
  intro he
  apply ha
  have h := congrArg (fun p : (I → A) →L[ℂ] (I → A) => p (fun _ => a) i) he
  change Pi.single (M := fun _ : I => A) i a i = 0 at h
  rwa [Pi.single_eq_same] at h

omit [FiniteDimensional ℂ A] [FiniteDimensional ℂ B] in
theorem block_left (hX : Simple X) (hR : Concise R) {p : P} (hp : p ∈ adj (mixed X R))
    (i : I) (a : I → A) : p.1 a i = diagAt i p.1.toLinearMap (a i) := by
  apply sub_eq_zero.mp
  apply hR.1
  intro b
  rw [map_sub,LinearMap.sub_apply,sub_eq_zero]
  exact adjoint_block_left hX hp i a b

omit [FiniteDimensional ℂ A] [FiniteDimensional ℂ B] in
theorem block_right (hX : Simple X) (hR : Concise R) {p : P} (hp : p ∈ adj (mixed X R))
    (i : I) (b : I → B) : p.2 b i = diagAt i p.2.toLinearMap (b i) := by
  apply sub_eq_zero.mp
  apply hR.2.1
  intro a
  rw [map_sub,sub_eq_zero]
  exact adjoint_block_right hX hp i a b

theorem mark_mem (hX : Simple X) (hR : Concise R) (i : I) :
    mark i ∈ center (mixed X R) := by
  refine ⟨adjoint_place (R := R) (p := LinearMap.id) (q := LinearMap.id) (fun _ _ => rfl) X i,?_⟩
  intro p hp
  unfold Commute SemiconjBy
  apply Prod.ext
  · apply ContinuousLinearMap.ext; intro a
    funext j
    change Pi.single (M := fun _ : I => A) i (p.1 a i) j = p.1 (Pi.single (M := fun _ : I => A) i (a i)) j
    rw [block_left hX hR hp j,block_left hX hR hp i]
    by_cases hij : j = i
    · subst j; simp
    · simp [Pi.single_eq_of_ne hij]
  · apply ContinuousLinearMap.ext; intro b
    funext j
    change Pi.single (M := fun _ : I => B) i (p.2 b i) j = p.2 (Pi.single (M := fun _ : I => B) i (b i)) j
    rw [block_right hX hR hp j,block_right hX hR hp i]
    by_cases hij : j = i
    · subst j; simp
    · simp [Pi.single_eq_of_ne hij]

theorem matching [Nontrivial A] (hX : Simple X) (hR : Concise R)
    (hC : ∀ u, CentralProj R u → u = 0 ∨ u = LinearMap.id)
    (p : I → P) (hp : ∀ i, p i ∈ center (mixed X R)) (he : ∀ i, p i * p i = p i)
    (hn : ∀ i, (p i).1 ≠ 0) (ho : ∀ i j, i ≠ j → p i * p j = 0) :
    ∃ σ : Equiv.Perm I, ∀ i, (p (σ i)).1 = (mark i : P).1 := by
  let d := fun i j => diagAt j (p i).1.toLinearMap
  have hd (i j : I) : d i j = 0 ∨ d i j = LinearMap.id :=
    hC _ (central_diag hX (central_left (hp i) (he i)) j)
  have hne (i : I) : ∃ j, d i j = LinearMap.id := by
    by_contra! h
    apply hn i
    apply ContinuousLinearMap.ext
    intro a
    funext j
    exact (block_left hX hR (hp i).1 j a).trans (by change d i j _ = 0; rw [(hd i j).resolve_right (h j)]; rfl)
  have huniq (i k j : I) (hi : d i j = LinearMap.id) (hk : d k j = LinearMap.id) : i = k := by
    by_contra h
    obtain ⟨a,ha⟩ := exists_ne (0 : A)
    have hz := congrArg (fun u : P => u.1 (fun _ => a) j) (ho i k h)
    change (p i).1 ((p k).1 (fun _ => a)) j = 0 at hz
    rw [block_left hX hR (hp i).1 j,block_left hX hR (hp k).1 j] at hz
    change d i j (d k j a) = 0 at hz
    rw [hi,hk] at hz
    exact ha hz
  choose f hf using hne
  have hi : Function.Injective f := fun i j hij => huniq i j (f i) (hf i) (hij.symm ▸ hf j)
  let e : Equiv.Perm I := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hi)
  refine ⟨e.symm,fun i => ?_⟩
  apply ContinuousLinearMap.ext
  intro a
  funext j
  have h1 : d (e.symm i) i = LinearMap.id := by simpa using (show
      d (e.symm i) (e (e.symm i)) = LinearMap.id from hf _)
  rw [block_left hX hR (hp _).1 j]
  change d (e.symm i) j (a j) = Pi.single (M := fun _ : I => A) i (a i) j
  by_cases h : j = i
  · subst j; rw [h1,Pi.single_eq_same]; rfl
  · have hz := (hd (e.symm i) j).resolve_right fun he' => h
      (by simpa using congrArg e (huniq (e.symm i) (e.symm j) j he'
        (by simpa using (show d (e.symm j) (e (e.symm j)) = LinearMap.id from hf _))).symm)
    rw [hz,Pi.single_eq_of_ne h]
    rfl

end ATG.Cancellation.Moving
