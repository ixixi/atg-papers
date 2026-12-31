module

public import ATG.A.Planar.Network

/-! Interpolation with one shared index and elimination of polynomial
overhead. All other tensor legs stay at their original sites. -/

@[expose] public section
noncomputable section
namespace ATG.A.Network

open Shape Finset

variable {I : Type} [Fintype I] {s : Shape I} {a b c : Point}

theorem length_nonneg (a b : Point) : 0 ≤ length a b := Real.sqrt_nonneg _

theorem semi_nonneg (a b c : Point) : 0 ≤ semi a b c := by
  unfold semi
  linarith [length_nonneg a b, length_nonneg b c, length_nonneg a c]

theorem remove_cost {x y w M : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hw : 0 ≤ w) (hM : 0 ≤ M)
    (h : ∀ n : ℕ, 0 < n → x ^ n ≤ y ^ n * (n * M + 1) ^ w) : x ≤ y := by
  rcases hw.eq_or_lt with he|hw
  · simpa [← he] using h 1 one_pos
  have hi := inv_pos.mpr hw
  apply (Real.rpow_le_rpow_iff hx hy hi).mp
  apply subexponential (c := M) (d := 1) (by positivity)
  intro n hn
  have hh := Real.rpow_le_rpow (by positivity) (h n hn) hi.le
  rw [Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (by positivity), mul_inv_cancel₀ hw.ne', Real.rpow_one] at hh
  simpa only [← Real.rpow_natCast, ← Real.rpow_mul hx, ← Real.rpow_mul hy,
    mul_comm] using hh

def grade (A B C : I → ℕ) (d : ℕ) (X : I → ℂ) : I → ℂ :=
  fun i => if A i + B i + C i = d then X i else 0

theorem grade_bound (H : NetworkValue) {A B C : I → ℕ}
    (ha : Reads s a A) (hb : Reads s b B) (hc : Reads s c C)
    (X : I → ℂ) {d m : ℕ} (hd : d < m) (hm : ∀ i, A i + B i + C i < m) :
    H.val s (grade A B C d X) ≤ H.val s X * (m : ℝ) ^ semi a b c := by
  classical
  have : NeZero m := ⟨by omega⟩
  obtain ⟨w, hw⟩ := interpolate_weight hd
  rw [← Fintype.card_fin m]
  refine H.coherent a b c X _ (fun i j => delta i j)
    (fun i _ t => w t * (t.val:ℂ) ^ A i)
    (fun i _ t => (t.val:ℂ) ^ B i) (fun i _ t => (t.val:ℂ) ^ C i) (local_delta s)
    (fun _ _ _ _ hi _ => by rw [ha _ _ hi]) (fun _ _ _ _ hi _ => by rw [hb _ _ hi])
    (fun _ _ _ _ hi _ => by rw [hc _ _ hi]) ?_
  intro i
  have hh (t : Fin m) : w t * (t.val:ℂ)^A i * (t.val:ℂ)^B i * (t.val:ℂ)^C i =
      w t * (t.val:ℂ)^(A i + B i + C i) := by simp [pow_add,mul_assoc]
  simp [delta,ite_mul,hh,hw _ (hm i),grade]

omit [Fintype I] in
theorem Reads.sum_power {A : I → ℕ} (ha : Reads s a A) (n : ℕ) :
    Reads (copies n s) a (fun i => ∑ j, A (i j)) := by
  intro x y h
  exact sum_congr rfl (fun i _ => ha _ _ (h i))

theorem minimal_grade (H : NetworkValue) {A B C : I → ℕ}
    (ha : Reads s a A) (hb : Reads s b B) (hc : Reads s c C)
    (X : I → ℂ) {d : ℕ} (hl : ∀ i, X i ≠ 0 → d ≤ A i + B i + C i) :
    H.val s (grade A B C d X) ≤ H.val s X := by
  classical
  let M := d + ∑ i, (A i + B i + C i)
  apply remove_cost (M := M) (H.nonneg _ _) (H.nonneg _ _) (semi_nonneg a b c) (by positivity)
  intro n _
  let D := fun i : Fin n → I => ∑ j, A (i j)
  let E := fun i : Fin n → I => ∑ j, B (i j)
  let F := fun i : Fin n → I => ∑ j, C (i j)
  have he (i) : D i + E i + F i = ∑ j, (A (i j) + B (i j) + C (i j)) := by
    simp [D,E,F,sum_add_distrib]
  have hd : n * d < n * M + 1 := Nat.lt_succ_of_le (Nat.mul_le_mul_left n (by unfold M;omega))
  have hm (i) : D i + E i + F i < n * M + 1 := by
    rw [he]
    apply Nat.lt_succ_of_le
    calc
      _ ≤ ∑ _j : Fin n, M := by
        apply sum_le_sum
        intro j _
        have hx := single_le_sum (f := fun i => A i + B i + C i) (by intros;omega) (mem_univ (i j))
        unfold M
        omega
      _ = _ := by simp
  have hp : powerArray n (grade A B C d X) = grade D E F (n*d) (powerArray n X) := by
    funext i
    by_cases hn : ∀ j, X (i j) ≠ 0
    · have hle (j : Fin n) (_ : j ∈ univ) := hl _ (hn j)
      have hiff := sum_eq_sum_iff_of_le hle
      simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mem_univ,forall_true_left] at hiff
      by_cases h : D i + E i + F i = n*d
      · have hh := hiff.mp ((he i).symm.trans h).symm
        simp [grade,powerArray,h,← hh]
      rw [grade,ite_eq_right h,powerArray]
      obtain ⟨j,hj⟩ : ∃ j, d ≠ A (i j) + B (i j) + C (i j) := by
        by_contra! hh
        exact h ((he i).trans (hiff.mpr hh).symm)
      exact prod_eq_zero (mem_univ j) (by simp [grade,Ne.symm hj])
    push Not at hn
    obtain ⟨j,hj⟩ := hn
    have hx : powerArray n X i = 0 := prod_eq_zero (mem_univ j) hj
    rw [grade,hx,ite_self]
    exact prod_eq_zero (mem_univ j) (by simp [grade,hj])
  rw [← H.power, ← H.power s n X, hp]
  simpa using grade_bound H (ha.sum_power n) (hb.sum_power n) (hc.sum_power n)
    (powerArray n X) hd hm

end ATG.A.Network
