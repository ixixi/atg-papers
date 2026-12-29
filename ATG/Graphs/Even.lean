module

public import ATG.Graphs.SliceEdges

/-! Even cycles with a distinguished left side. Excesses are in natural units. -/

@[expose] public section
noncomputable section
namespace ATG.Graphs

open ATG.A ATG.Types Filter Topology Real Finset Equiv
open scoped Classical

variable {m : ℕ} [NeZero m] {J : Type} [Fintype J] {f : Evaluation}

def stepEnd (s : J → ZMod m) (e : ZMod m × J) := e.1 + s e.2

def stepFee (f : Evaluation) (s : J → ZMod m) := fee f Prod.fst (stepEnd s)

def bitStep (m : ℕ) (b : Bool) : ZMod m := if b then 1 else 0

def cycleFee (f : Evaluation) (m : ℕ) : ℝ :=
  if h : m = 0 then 0 else
    let _ : NeZero m := ⟨h⟩
    stepFee f (bitStep m)

def cycleGain (f : Evaluation) (m : ℕ) :=
  cycleFee f m - 3/2*log m - log 2/2

theorem cycleFee_eq (f : Evaluation) (m : ℕ) [NeZero m] :
    cycleFee f m = fee f Prod.fst (stepEnd (bitStep m)) := by
  rw [cycleFee,dite_eq_right (NeZero.ne m),stepFee]

omit [NeZero m] in
theorem cycle_simple (h : 2 ≤ m) :
    Function.Injective (pair Prod.fst (stepEnd (bitStep m))) := by
  have : Fact (1 < m) := ⟨h⟩
  rintro ⟨x,i⟩ ⟨y,j⟩ he
  simp only [pair,stepEnd,Prod.mk.injEq] at he
  obtain ⟨rfl,he⟩ := he
  cases i <;> cases j <;> simp [bitStep] at *

omit [NeZero m] in
theorem cycle_moves (e d : ZMod m × Bool) :
    MapsEdge Prod.fst (stepEnd (bitStep m)) e d := by
  have ht (x : ZMod m) (j : Bool) :
      MapsEdge Prod.fst (stepEnd (bitStep m)) (0,j) (x,j) := by
    exact ⟨Equiv.addLeft x,Equiv.addLeft x,prodCongr (Equiv.addLeft x) (Equiv.refl _),
      by simp,fun _ => rfl,by intro a; simp [stepEnd,add_assoc]⟩
  obtain ⟨x,i⟩ := e
  obtain ⟨y,j⟩ := d
  refine (ht x i).symm.trans (MapsEdge.trans ?_ (ht y j))
  by_cases he : i=j
  · subst j
    exact MapsEdge.refl _ _ _
  have hv : (!i) = j := by cases i <;> cases j <;> simp_all
  let v := Equiv.neg (ZMod m)
  refine ⟨v,v.trans (Equiv.addLeft 1),prodCongr v (⟨Bool.not,Bool.not,by decide,by decide⟩ : Perm Bool),by simp [v,hv],fun _ => rfl,?_⟩
  rintro ⟨x,b⟩
  cases b <;> simp [v,stepEnd,bitStep]
  ring

theorem cycle_flat (hf : Both f) (h : 2 ≤ m) :
    gain f Prod.fst (stepEnd (bitStep m)) (flat (ZMod m × Bool)) = cycleGain f m ∧
    information Prod.fst (stepEnd (bitStep m)) (flat (ZMod m × Bool)) = log m - log 2 := by
  let s := bitStep m
  have hm : 0 < (m:ℝ) := by positivity
  have he : marginal (stepEnd s) (flat (ZMod m × Bool)) = flat (ZMod m) := by
    let e : Equiv.Perm (ZMod m × Bool) :=
      { toFun := fun x => (stepEnd s x,x.2)
        invFun := fun x => (x.1-s x.2,x.2)
        left_inv := by rintro ⟨x,j⟩; simp [stepEnd]
        right_inv := by rintro ⟨x,j⟩; simp [stepEnd] }
    apply Eq.trans _ (flat_fst (I:=Bool))
    funext i
    exact Fintype.sum_equiv e _ _ fun _ => rfl
  unfold s at he
  rw [gain_flat hf.1.1 hf.1.2,premium_score _ _ _ (cycle_simple h),
    transitive_exact hf.1.1 hf.1.2 cycle_moves,cycleGain,cycleFee_eq,score,information,
    entropy_injection _ _ (cycle_simple h),flat_fst,he,flat_entropy,flat_entropy,
    Fintype.card_prod,Fintype.card_bool,ZMod.card,Nat.cast_mul,Nat.cast_ofNat,
    log_mul hm.ne' (by positivity)]
  constructor <;> ring

theorem diagonal_fee (hf : LocalRules f) (D : Type) [Fintype D] [DecidableEq D] :
    fee f (id : D → D) id = 3/2 * log (Fintype.card D) := by
  have he : edges (id : D → D) id = listTensor (1 : Matrix D D ℂ) := by
    funext i j k
    by_cases h : i=j <;> simp [edges,listTensor,h,Matrix.one_apply]
  rw [fee,he]
  exact congrArg (fun x => 3/2 * log x) (triple_diagonal hf D)

theorem join_saturated (hf : Both f) :
    let z := pair (id : Bool → Bool) id
    0 < information z z (flat Bool) ∧
      typePrice f id id (flat Bool) + typePrice f id id (flat Bool) =
        typePrice f z z (flat Bool) + 3/2 * information z z (flat Bool) := by
  intro z
  have he : ∀ i j, z i = z j ↔ id i = id j := by simp [z,pair]
  have hi : information z z (flat Bool) = log 2 := by
    rw [information_congr _ he he,information,marginal_id,
      entropy_injection _ _ (fun _ _ h => congrArg Prod.fst h),flat_entropy,
      Fintype.card_bool,Nat.cast_ofNat]
    ring
  have ht : typePrice f id id (flat Bool) = 3/2*log 2 := by
    have h : empirical (id : Bool → Bool) = flat Bool := by rw [empirical_marginal,marginal_id]
    have hm (a b : Bool) : MapsEdge id id a b :=
      ⟨swap a b,swap a b,swap a b,swap_apply_left _ _,fun _ => rfl,fun _ => rfl⟩
    rw [← h,typePrice_empirical hf.1.1 hf.1.2,Function.comp_id,transitive_exact hf.1.1 hf.1.2 hm,
      diagonal_fee hf.1.1,Fintype.card_bool,Nat.cast_ofNat]
  rw [hi,typePrice_congr hf.1.1 hf.1.2 flat_law he he,ht]
  exact ⟨log_pos (by norm_num),rfl⟩

end ATG.Graphs
