module

public import ATG.Graphs.Parity
public import ATG.Graphs.Coprime

/-! Discrepancies add under coprime products. -/

@[expose] public section
noncomputable section
namespace ATG.Graphs

open ATG.A ATG.Types Filter Topology Real Finset Equiv
open scoped Classical

variable {m n : ℕ} [NeZero m] [NeZero n] {J K : Type} [Fintype J] [Fintype K]
  [Nonempty J] [Nonempty K] {f : Evaluation}

def combined (s : J → ZMod m) (t : K → ZMod n) (i : J × K) :=
  combineMod (s i.1,t i.2)

theorem combined_fee (hf : Both f) (h : m.Coprime n) (s : J → ZMod m) (t : K → ZMod n) :
    stepFee f (combined s t) ≤ stepFee f s + stepFee f t := by
  rw [stepFee,stepFee,stepFee,← fee_mul hf.1.1 hf.1.2]
  let v := Equiv.ofBijective _ (combine_bijective h)
  let p := fun e : ZMod (m*n) × (J × K) =>
    (((v.symm e.1).1,e.2.1),((v.symm e.1).2,e.2.2))
  apply fee_le hf.1.1 hf.1.2 _ _ _ _ p
  · exact fun a b he => v.symm.injective he
  have hh (e : ZMod (m*n) × (J × K)) :
      combineMod (Prod.map (stepEnd s) (stepEnd t) (p e)) = stepEnd (combined s t) e := by
    change combineMod (v.symm e.1 + (s e.2.1,t e.2.2)) = _
    rw [combine_add h]
    exact congrArg (· + combined s t e.2) (v.apply_symm_apply e.1)
  intro a b he
  rw [← hh,← hh,he]

omit [Nonempty J] [Nonempty K] in
theorem combined_list (hf : LocalRules f) (hm : Multiplicative f)
    (h : m.Coprime n) (s : J → ZMod m) (t : K → ZMod n) :
    f (listTensor (orbitList (combined s t))) =
      f (listTensor (orbitList s)) * f (listTensor (orbitList t)) := by
  have he : f (listTensor (orbitList (combined s t))) =
      f (grouped (listTensor (orbitList s)) (listTensor (orbitList t))) := by
    let u := (ZMod.chineseRemainder h).toEquiv
    apply price_relabel hf.1 _ _ u u (Equiv.refl _)
    intro i j k
    by_cases hij : i=j
    · subst j
      simpa [listTensor,grouped,orbitList,combined,u] using phase_combine h (s k.1,t k.2) i
    by_cases h₁ : (u i).1 = (u j).1
    · have h₂ : (u i).2 ≠ (u j).2 := fun h' => hij (u.injective (Prod.ext h₁ h'))
      simp [listTensor,grouped,hij,h₂]
    simp [listTensor,grouped,hij,h₁]
  exact he.trans (hm _ _)

theorem combined_discrepancy (hf : System f) (h : m.Coprime n) (s : J → ZMod m) (t : K → ZMod n) :
    discrepancy f s + discrepancy f t ≤ discrepancy f (combined s t) := by
  have hs : 0 < f (listTensor (orbitList s)) := phase_positive hf.1.1 s id
  have ht : 0 < f (listTensor (orbitList t)) := phase_positive hf.1.1 t id
  unfold discrepancy bits
  rw [combined_list hf.1.1 hf.1.2.1 h,logb_mul hs.ne' ht.ne',Nat.cast_mul,
    log_mul (Nat.cast_ne_zero.mpr (NeZero.ne _)) (Nat.cast_ne_zero.mpr (NeZero.ne _))]
  linarith only [combined_fee hf.2 h s t]

theorem discrepancy_small (hf : System f) (M : ℕ) (hM : 2 ≤ M) (δ : ℝ) (hδ : 0 < δ) :
    ∃ m : ℕ, ∃ _h : NeZero m, M ≤ m ∧ discrepancy f (bitStep m) < δ := by
  by_contra! he
  have hh (k : ℕ) :
      ∃ n : ℕ, ∃ _h : NeZero n, ∃ J : Type, ∃ _ : Fintype J, ∃ _ : Nonempty J,
        ∃ s : J → ZMod n, (k+1:ℝ)*δ ≤ discrepancy f s := by
    induction k with
    | zero =>
      have hm : NeZero M := ⟨by omega⟩
      exact ⟨M,hm,Bool,inferInstance,inferInstance,bitStep M,by simpa using he M hm le_rfl⟩
    | succ k ih =>
      obtain ⟨n,hn,J,_,_,s,hs⟩ := ih
      let m := 1+M*n
      have hm : M ≤ m := by
        have := Nat.le_mul_of_pos_right M (Nat.pos_of_ne_zero hn.out)
        unfold m
        omega
      have hn' : NeZero m := ⟨by omega⟩
      have hc : n.Coprime m := (Nat.coprime_add_mul_right_right _ _ _).mpr (by simp)
      refine ⟨n*m,inferInstance,J × Bool,inferInstance,inferInstance,combined s (bitStep m),?_⟩
      push_cast
      linarith only [combined_discrepancy hf hc s (bitStep m),hs,he m hn' hm]
  obtain ⟨k,hk⟩ := exists_nat_gt (3/2 * log 2/δ)
  obtain ⟨n,hn,J,_,_,s,hs⟩ := hh k
  linarith only [hs,(div_lt_iff₀ hδ).mp hk,hδ,discrepancy_le hf s]

end ATG.Graphs
