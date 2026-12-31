module

public import ATG.Graphs.Interpolation

/-! A cyclic frequency set with unique bounded digit expansions. -/

@[expose] public section
noncomputable section
namespace ATG.Graphs

open ATG.A Finset Real Filter Topology

variable {n q b m : ℕ}

def radix (b : ℕ) (c : Fin q → Fin (n+1)) : ℕ :=
  ∑ j, (c j).val * b^j.val

theorem radix_succ (c : Fin (q+1) → Fin (n+1)) :
    radix b c = (c 0).val + b * radix b (fun j : Fin q => c j.succ) := by
  simp only [radix, Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one, mul_sum, Fin.val_succ]
  congr 1
  apply sum_congr rfl
  intro i _
  ring

theorem radix_le (h : n+2 ≤ b) (c : Fin q → Fin (n+1)) :
    radix b c + 1 ≤ b^q := by
  induction q with
  | zero => simp [radix]
  | succ q ih =>
    have hi := Nat.mul_le_mul_left b (ih (fun j : Fin q => c j.succ))
    rw [Nat.mul_add,Nat.mul_one] at hi
    rw [radix_succ, pow_succ']
    have := (c 0).isLt
    omega

theorem radix_lt (h : n+2 ≤ b) (hq : 0 < q) (c : Fin q → Fin (n+1)) :
    radix b c < b^q - 1 := by
  cases q with
  | zero => omega
  | succ q =>
    have hi := Nat.mul_le_mul_left b (radix_le h (fun j : Fin q => c j.succ))
    rw [Nat.mul_add,Nat.mul_one] at hi
    rw [radix_succ, pow_succ']
    have := (c 0).isLt
    omega

theorem radix_injective (h : n+2 ≤ b) :
    Function.Injective (radix (n:=n) (q:=q) b) := by
  induction q with
  | zero => exact fun _ _ _ => Subsingleton.elim _ _
  | succ q ih =>
    intro c d e
    rw [radix_succ, radix_succ] at e
    have h₀ := congrArg (fun x => x % b) e
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (show (c 0).val < b by omega),
      Nat.mod_eq_of_lt (show (d 0).val < b by omega)] at h₀
    rw [h₀] at e
    have ht := ih (Nat.eq_of_mul_eq_mul_left (show 0 < b by omega) (Nat.add_left_cancel e))
    funext i
    cases i using Fin.cases with
    | zero => exact Fin.ext h₀
    | succ i => exact congrFun ht i

variable {J : Type} [Fintype J]

def shifts (m b : ℕ) (r : J ≃ Fin q) (j : J) : ZMod m := (b:ZMod m) ^ (r j).val

theorem frequency_radix (r : J ≃ Fin q) (c : J → Fin (n+1)) :
    frequency (shifts m b r) c = ↑(radix b (fun i => c (r.symm i))) := by
  unfold frequency radix
  push_cast
  apply Fintype.sum_equiv r
  intro i
  simp [shifts,nsmul_eq_mul]

theorem shifts_separate (h : n+2 ≤ b) (hq : 0 < q) (hm : m = b^q - 1)
    (r : J ≃ Fin q) : Function.Injective (frequency (n:=n) (shifts m b r)) := by
  intro c d e
  rw [frequency_radix,frequency_radix,ZMod.natCast_eq_natCast_iff',
    Nat.mod_eq_of_lt (hm.symm ▸ radix_lt h hq (fun i => c (r.symm i))),
    Nat.mod_eq_of_lt (hm.symm ▸ radix_lt h hq (fun i => d (r.symm i)))] at e
  funext j
  simpa using congrFun (radix_injective h e) (r j)

theorem shifts_injective (h : 3 ≤ b) (hq : 0 < q) (hm : m = b^q - 1)
    (r : J ≃ Fin q) : Function.Injective (shifts m b r) := by
  classical
  let tag := fun i : J => fun j : J => if i = j then (1:Fin (1+1)) else 0
  have ht (i : J) : frequency (shifts m b r) (tag i) = shifts m b r i := by
    unfold frequency
    rw [Fintype.sum_eq_single i]
    · simp [tag]
    · intro j hj
      simp [tag, Ne.symm hj]
  intro i j e
  rw [← ht, ← ht] at e
  have hi := shifts_separate (n:=1) h hq hm r e
  by_contra hn
  simpa [tag,hn] using congrFun hi j

/-- Choose the interpolation order before fixing the evaluation. -/
theorem order_exists (D : ℝ) :
    ∃ n : ℕ, 0 < n ∧ D * (logb 2 (n:ℝ) + 2) < n/2 := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun n : ℕ => log n / (n:ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp ht
  have hi : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp ht
  have hu := ((hl.div_const (log 2)).add (hi.const_mul 2)).const_mul D
  simp only [zero_div,mul_zero,add_zero] at hu
  obtain ⟨n,h,h₀⟩ := ((hu.eventually (gt_mem_nhds (show (1:ℝ)/2 > 0 by norm_num))).and
    (eventually_gt_atTop (0:ℕ))).exists
  refine ⟨n,h₀,?_⟩
  change D * (log n / (n:ℝ) / log 2 + 2 * (n:ℝ)⁻¹) < 1/2 at h
  have hm := mul_lt_mul_of_pos_right h (show (0:ℝ)<n by positivity)
  unfold logb
  convert hm using 1 <;> field_simp

theorem small_cost {d : ℝ} (hd : 0 ≤ d) (hn : 0 < n)
    (ho : (3/2:ℝ) * d * q * (logb 2 n + 2) < n/2)
    (hm : m = (2*n+1)^q-1) (hm' : 0 < m) :
    (3/2:ℝ) * d * logb 2 m < n/2 := by
  have h : m ≤ (2^2*n)^q :=
    (hm.le.trans (Nat.sub_le _ _)).trans (Nat.pow_le_pow_left (by norm_num; omega) _)
  have h₁ := logb_le_logb_of_le (by norm_num : (1:ℝ) < 2)
    (show (0:ℝ) < m by positivity) (show (m:ℝ) ≤ ((2:ℝ)^2*n)^q by exact_mod_cast h)
  rw [logb_pow, logb_mul (by positivity) (by positivity),logb_pow,
    logb_self_eq_one (by norm_num)] at h₁
  push_cast at h₁
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left h₁ (by positivity)) (by linarith)

theorem harmonic_power_gap {k : ℕ} {f : Evaluation} (hf : WalshRules f)
    (n : ℕ) [NeZero m] (r : Word k ≃ Fin q)
    (hs : Function.Injective (frequency (n:=n) (shifts m b r))) :
    (n:ℝ) * (k * bits (f (listTensor harmonic)) - 2*k + (3/2:ℝ)*logb 2 m) ≤
      (3/2:ℝ) * (4:ℝ)^k * logb 2 m + n * bits (f (circulant (shifts m b r))) := by
  have he : f (listTensor (wordList k harmonic)) = f (listTensor harmonic)^k := by
    rw [wordList_tensor, power_value hf.1 hf.2.1]
  have ht := transmit hf.1 hf.2.1 _ hs (wordList k harmonic)
    (by rw [he]; exact pow_pos (harmonic_positive hf.1) _)
  have hc : Fintype.card (Fin k → Bool × ZMod 2) = 4^k := by
    simp [ZMod.card]
  rw [he, hc, Nat.cast_pow, Nat.cast_ofNat, logb_pow,
    show logb 2 4 = 2 by
      rw [show (4:ℝ) = 2^2 by norm_num, logb_pow,logb_self_eq_one (by norm_num)]
      norm_num] at ht
  unfold bits at ht ⊢
  rw [logb_pow] at ht
  linarith

/-- A graph independent of the evaluation. The lower bound is in bits and
is measured from the entropy of a uniform edge of the regular graph. -/
theorem fixed_circulant_gap (k : ℕ) (hk : 1000 ≤ k) :
    ∃ n m : ℕ, ∃ _ : NeZero m, ∃ r : Word k ≃ Fin (2^k),
      0 < n ∧ m = (2*n+1)^(2^k)-1 ∧ Function.Injective (shifts m (2*n+1) r) ∧
      ∀ f : Evaluation, WalshRules f →
        (3/2:ℝ)*logb 2 (2*m) + k/2 + 1/2 < bits (f (circulant (shifts m (2*n+1) r))) := by
  obtain ⟨n,hn,ho⟩ := order_exists ((3/2:ℝ) * 4^k * ↑((2:ℕ)^k))
  let m := (2*n+1)^(2^k)-1
  have hq : 0 < 2^k := by positivity
  have h₀ : 0 < m := by
    have := one_lt_pow₀ (by omega : 1 < 2*n+1) hq.ne'
    unfold m
    omega
  have : NeZero m := ⟨h₀.ne'⟩
  let r : Word k ≃ Fin (2^k) := Fintype.equivFinOfCardEq (card_word k)
  refine ⟨n,m,‹NeZero m›,r,hn,rfl,shifts_injective (by omega) hq rfl r,?_⟩
  intro f hf
  have hc := small_cost (d := (4:ℝ)^k) (by positivity) hn ho rfl h₀
  have h := harmonic_power_gap (m:=m) (b:=2*n+1) hf n r
    (shifts_separate (by omega) hq rfl r)
  have hk' : (1000:ℝ) ≤ k := by exact_mod_cast hk
  have h₁ := mul_lt_mul_of_pos_left (harmonic_gap hf) (show (0:ℝ) < k by linarith)
  have h₂ := mul_lt_mul_of_pos_left
    (show (5/2:ℝ)*k + 2.8 < k * bits (f (listTensor harmonic)) by linarith)
    (show (0:ℝ) < n by positivity)
  rw [logb_mul (by positivity) (by positivity),logb_self_eq_one (by norm_num)]
  apply lt_of_mul_lt_mul_left _ (show (0:ℝ) ≤ n by positivity)
  linarith

end ATG.Graphs
