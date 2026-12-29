module

public import ATG.Cancellation.MultiPairs

/-! The two inputs decompose by ordered pairs, with opposite block indices. -/

@[expose] public section
noncomputable section
namespace ATG.Cancellation.Multi

open Module LinearMap
open scoped TensorProduct Classical

variable {I V A B C : Type}
  [AddCommGroup V] [Module ℂ V] [AddCommGroup A] [Module ℂ A]
  [AddCommGroup B] [Module ℂ B] [AddCommGroup C] [Module ℂ C]
  (X : I → V) (R : A →ₗ[ℂ] B →ₗ[ℂ] C)

def diff : (End ℂ A × End ℂ B) →ₗ[ℂ] A →ₗ[ℂ] B →ₗ[ℂ] C :=
  (L R).coprod (-(M R))

theorem diff_apply (u : End ℂ A × End ℂ B) (a : A) (b : B) :
    diff R u a b = R (u.1 a) b - R a (u.2 b) := by rw [sub_eq_add_neg]; rfl

theorem diff_ker (u : End ℂ A × End ℂ B) : u ∈ ker (diff R) ↔ L R u.1 = M R u.2 := by
  rw [mem_ker,← sub_eq_zero (a := L R u.1) (b := M R u.2),sub_eq_add_neg]
  rfl

variable [Fintype I]

def count : ℕ := (Finset.univ.filter (fun t : I × I => ∃ c : ℂ, X t.1 = c • X t.2)).card

variable [DecidableEq I]

def entry (p : End ℂ (I → A)) (i j : I) : End ℂ A :=
  (LinearMap.proj i).comp (p.comp (LinearMap.single ℂ _ j))

def assemble (f : I → I → End ℂ A) : End ℂ (I → A) where
  toFun a i := ∑ j, f i j (a j)
  map_add' a b := by ext; simp [Finset.sum_add_distrib]
  map_smul' t a := by ext; simp [Finset.smul_sum]

theorem entry_assemble (f : I → I → End ℂ A) (i j : I) :
    entry (assemble f) i j = f i j := by
  ext a
  change (∑ k, f i k ((Pi.single j a : I → A) k)) = _
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hk
    simp [Pi.single_eq_of_ne hk]
  · simp

theorem assemble_entry (p : End ℂ (I → A)) : assemble (entry p) = p := by
  apply LinearMap.ext; intro a; funext i
  change (∑ j, p (Pi.single j (a j)) i) = p a i
  rw [← Finset.sum_apply,← map_sum,Finset.univ_sum_single]

local notation "Inputs" => End ℂ (I → A) × End ℂ (I → B)

def blocks (u : Inputs) (t : I × I) : End ℂ A × End ℂ B :=
  (entry u.1 t.1 t.2,entry u.2 t.2 t.1)

def blockEquiv (S : Submodule ℂ (Inputs)) (U : I × I → Submodule ℂ (End ℂ A × End ℂ B))
    (he : ∀ u, u ∈ S ↔ ∀ t, blocks u t ∈ U t) :
    S ≃ₗ[ℂ] (∀ t, U t) where
  toFun u t := ⟨blocks u.val t,(he _).mp u.property t⟩
  invFun w := ⟨(assemble (fun i j => (w (i,j)).val.1),assemble (fun i j => (w (j,i)).val.2)),
    (he _).mpr fun t => by
      rcases t with ⟨i,j⟩
      simpa only [blocks,entry_assemble] using (w (i,j)).property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv u := by apply Subtype.ext; change (assemble (entry u.val.1),assemble (entry u.val.2)) = _
                   rw [assemble_entry,assemble_entry]
  right_inv w := by
    funext t
    rcases t with ⟨i,j⟩
    apply Subtype.ext
    simp [blocks,entry_assemble]

theorem diff_block (u : Inputs) :
    u ∈ ker (diff (mixed X R)) ↔ ∀ t, blocks u t ∈ block R (X t.1) (X t.2) := by
  rw [diff_ker]
  constructor
  · intro he t a b
    have hm := LinearMap.congr_fun (LinearMap.congr_fun he (Pi.single t.2 a)) (Pi.single t.1 b)
    change mixed X R (u.1 _) _ = mixed X R _ (u.2 _) at hm
    rw [Stab.mixed_single_left,Stab.mixed_single_right] at hm
    exact hm
  · intro h
    apply LinearMap.pi_ext
    intro i a
    apply LinearMap.pi_ext
    intro j b
    change mixed X R (u.1 (Pi.single i a)) (Pi.single j b) =
      mixed X R (Pi.single i a) (u.2 (Pi.single j b))
    rw [Stab.mixed_single_right,Stab.mixed_single_left]
    exact h (j,i) a b

variable [FiniteDimensional ℂ A] [FiniteDimensional ℂ B]

omit [DecidableEq I] in
theorem diff_dimension (hx : ∀ i, X i ≠ 0) :
    finrank ℂ (ker (diff (mixed X R))) =
      Fintype.card I ^ 2 * delta R + h R * count X := by
  let e := blockEquiv _ (fun t => block R (X t.1) (X t.2)) (diff_block X R)
  rw [e.finrank_eq,Module.finrank_pi_fintype]
  simp_rw [fun t : I × I => block_dimension R (hx t.1) (hx t.2)]
  rw [Finset.sum_add_distrib,← Finset.sum_filter]
  simp [count,pow_two,Nat.mul_comm]

end ATG.Cancellation.Multi
