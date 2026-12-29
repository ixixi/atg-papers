module

public import ATG.Graphs.TypeGap
public import ATG.Graphs.CycleNumber

/-! The graph of prescribed radix, the exact Walsh multiplicities and the uniform orbit count. -/

@[expose] public section
noncomputable section
namespace ATG.Graphs

open ATG.A ATG.Types Filter Topology Real Finset Equiv
open scoped Classical

theorem harmonic_usage (k : ℕ) :
    Function.Bijective (assign (k:=k)) := by
  refine ⟨assign_injective,?_⟩
  rintro ⟨w,b⟩
  cases b
  · exact ⟨(.inl (fun i => (w i).2),fun i => (w i).1),rfl⟩
  refine ⟨(.inr (fun i => (w i).2),fun i => !(w i).1),?_⟩
  simp [assign]

theorem harmonic_normalization (k : ℕ) (b : Fin k → Bool) (y : Word k) :
    normalize (.inl y,b) = ((2:ℂ)^((univ.filter fun i => b i = true).card))⁻¹ := by
  simp only [normalize,multiplier,← prod_filter,prod_const,inv_pow]

theorem translate_count {m : ℕ} [NeZero m] {I : Type} [Fintype I] (a : I → ZMod m)
    (v : ZMod m) : tally (fun p : I × ZMod m => a p.1 + p.2) v = Fintype.card I := by
  let e : {p : I × ZMod m // a p.1 + p.2 = v} ≃ I :=
    { toFun := fun p => p.val.1
      invFun := fun i => ⟨(i,v-a i),by simp⟩
      left_inv := by
        rintro ⟨⟨i,b⟩,h⟩
        change a i + b = v at h
        simp [← h]
      right_inv := fun _ => rfl }
  rw [tally_card]
  exact Fintype.card_congr e

theorem two_frequencies_collide (m n : ℕ) [NeZero m] (hn : 0 < n) :
    ¬ Function.Injective (frequency (n:=n) (bitStep m)) := by
  let u : Bool → Fin (n+1) := fun b => if b then 0 else ⟨1,by omega⟩
  let v : Bool → Fin (n+1) := fun _ => 0
  have h : frequency (bitStep m) u = frequency (bitStep m) v := by
    simp [frequency,bitStep,u,v]
  intro hi
  have hh := congrArg Fin.val (congrFun (hi h) false)
  simp [u,v] at hh

theorem specified_circulant (k : ℕ) (hk : 1000 ≤ k) :
    ∃ n m : ℕ, ∃ _ : NeZero m, ∃ r : Word k ≃ Fin (2^k),
      0 < n ∧ m = (2*n+1)^(2^k)-1 ∧
      let s := shifts m (2*n+1) r
      Function.Injective (pair Prod.fst (endpoint s)) ∧
      (∀ e e', MapsEdge Prod.fst (endpoint s) e e') ∧
      IsMaxOn (score Prod.fst (endpoint s)) (laws _) (flat _) ∧
      score Prod.fst (endpoint s) (flat _) + log 2 / 2 =
        3/2 * log ((2*m:ℕ):ℝ) + ((k:ℝ)+1)/2 * log 2 ∧
      ∀ f : Evaluation, System f →
        3/2 * log ((2*m:ℕ):ℝ) + ((k:ℝ)+1)/2 * log 2 < fee (middle f) Prod.fst (endpoint s) := by
  obtain ⟨n,m,h₀,r,hn,hm,hi,hp⟩ := fixed_circulant_gap k hk
  refine ⟨n,m,h₀,r,hn,hm,?_⟩
  intro s
  have hl := log_pos (by norm_num : (1:ℝ)<2)
  have he : log 2 * logb 2 (2*m) = log (2*m) := by
    rw [logb,mul_div_cancel₀ _ hl.ne']
  refine ⟨simple_circulant s hi,edge_transitive hn (by positivity) hm r,flat_max s,?_,?_⟩
  · rw [flat_score r s,Nat.cast_mul,Nat.cast_ofNat]
    linarith only [he]
  intro f hf
  have h := mul_lt_mul_of_pos_left (hp f hf.1) hl
  have ha : circulant s = fun i j e => edges Prod.fst (endpoint s) i e j := by
    funext i j e
    simp [circulant,edges,endpoint,stepSize]
  have hc : log 2 * bits (f (circulant s)) = fee (middle f) Prod.fst (endpoint s) := by
    rw [ha]
    exact charge_middle _ _ _
  rw [Nat.cast_mul,Nat.cast_ofNat,← hc]
  unfold s
  linarith only [h,he]

end ATG.Graphs
