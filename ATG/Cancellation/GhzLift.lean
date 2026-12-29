module

public import ATG.Cancellation.GhzLabel


/-! Choose an invertible approximating sequence and lift orthogonal label projections. -/

@[expose] public section
noncomputable section
namespace ATG.Cancellation.Moving

open Module Filter
open scoped Topology TensorProduct

variable {A B : Type}
  [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A]
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]

theorem fix_pair {s : ℕ → Submodule ℂ (Pair A B)} {t : Submodule ℂ (Pair A B)}
    (h : Upper s t) (hd : ∀ n, finrank ℂ (s n) = finrank ℂ t) (hs : ∀ n x, x ∈ s n → step x ∈ s n)
    (p : Pair A B) (ht : p ∈ t) (hp : p * p = p) :
    ∃ z : ℕ → Pair A B, (∀ n, z n ∈ s n) ∧ (∀ n, z n * z n = z n) ∧ Tendsto z atTop (𝓝 p) :=
  Upper.idempotent (E := Pair A B) h hd hs p ht hp

variable {I V D : Type} [Fintype I] [DecidableEq I] [Nontrivial A]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup D] [Module ℂ D]
  {X Y : I → V} {R : A →ₗ[ℂ] B →ₗ[ℂ] D}
local notation "P" => Pair (I → A) (I → B)
local notation "Z" => (I → A) →ₗ[ℂ] (I → B) →ₗ[ℂ] (V ⊗[ℂ] D)

theorem small_idempotent {E : Type} [NormedRing E] {x : E} (he : x*x = x) (hn : ‖x‖ < 1) :
    x = 0 := by
  by_contra h
  have h' := norm_mul_le x x
  rw [he] at h'
  exact (not_lt.mpr h') (mul_lt_of_lt_one_right (norm_pos_iff.mpr h) hn)

set_option maxHeartbeats 400000 in
theorem lift_marks (hx : Simple X) (hy : Simple Y) (hR : Concise R) (T : ℕ → (Z))
    (ht : (∀ n, finrank ℂ (adj (T n)) = finrank ℂ (adj (mixed Y R))) → Upper (fun n => center (T n)) (center (mixed Y R))) (he : ∀ n, LocalEquiv (mixed X R) (T n)) :
    ∃ z : ℕ → I → P, (∀ i, Tendsto (fun n => z n i) atTop (𝓝 (mark i))) ∧
      (∀ n i, z n i ∈ center (T n)) ∧ (∀ n i, z n i * z n i = z n i) ∧
      (∀ᶠ n in atTop, (∀ i, (z n i).1 ≠ 0) ∧ (∀ i j, i ≠ j → z n i * z n j = 0)) := by
  obtain ⟨ha,hc⟩ := endpoints hx hy R
  have hd (n : ℕ) : finrank ℂ (adj (T n)) = finrank ℂ (adj (mixed Y R)) := by
    rw [← ha]; exact (dim_conjugate (he n)).1
  have hd' (n : ℕ) : finrank ℂ (center (T n)) = finrank ℂ (center (mixed Y R)) := by
    rw [← hc]; exact (dim_conjugate (he n)).2
  choose z hz hz' hlim using fun i => fix_pair (A := I → A) (B := I → B) (ht hd) hd'
    (fun n => center_step (T n)) _ (mark_mem hy hR i) (mark_squared i)
  refine ⟨fun n i => z i n,hlim,fun n i => hz i n,fun n i => hz' i n,?_⟩
  apply Eventually.and
  · exact eventually_all.mpr fun i => ((continuous_fst.tendsto _).comp (hlim i)).eventually_ne
      (mark_ne_zero i)
  · refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases h : i = j
    · exact Eventually.of_forall fun _ h' => (h' h).elim
    have hm := (hlim i).mul (hlim j)
    rw [mark_orthogonal h] at hm
    filter_upwards [hm.norm.eventually (gt_mem_nhds (show ‖(0 : P)‖ < 1 by simp))] with n hn _
    apply small_idempotent _ hn
    have hcomm := (hz i n).2 _ (hz j n).1
    rw [mul_assoc,←mul_assoc (z j n),← hcomm.eq,mul_assoc,hz' j n,←mul_assoc,hz' i n]

end ATG.Cancellation.Moving
