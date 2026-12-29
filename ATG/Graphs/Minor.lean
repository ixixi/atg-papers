module

public import ATG.Graphs.Powers
public import ATG.Graphs.Filters

/-! A nonzero minor with three positive cells gives an explicit two-sided filter on every power. -/

@[expose] public section
noncomputable section
namespace ATG.Graphs

open ATG.A ATG.Types Filter Topology Real Finset Equiv
open scoped Classical

variable {I J : Type} [Fintype I] [Fintype J] {p : I × J → ℝ}
  {f : Evaluation} {n : ℕ}

def tilted (t : ℝ) (z : Bool × Bool) :=
  (if z = (true,true) then t else 1) / (3+t)

theorem tilted_law {t : ℝ} (ht : 0 ≤ t) : tilted t ∈ laws (Bool × Bool) := by
  refine ⟨fun z => div_nonneg (by split <;> simp [ht]) (by positivity),?_⟩
  simp [tilted,Fintype.sum_prod_type]
  field_simp
  ring

theorem tilted_zero : tilted 0 = three (1/3) (1/3) := by
  funext ⟨i,j⟩
  cases i <;> cases j <;> norm_num [tilted,three,ATG.B.Cycle.cell]

theorem tilt_cost {u t : ℝ} (hu : 0 < u) (ht : 0 ≤ t) :
    weightedGain f Prod.fst Prod.snd (fun z : Bool × Bool =>
      u * if z = (true,true) then t else 1) = (3+t)*u * gain f Prod.fst Prod.snd (tilted t) := by
  let q := fun z : Bool × Bool => u * if z = (true,true) then t else 1
  have hq : total q = (3+t)*u := by
    simp [q,total,Fintype.sum_prod_type]
    ring
  have he : normalized q = tilted t := by
    funext z
    rw [normalized,hq]
    unfold q tilted
    field_simp
  change weightedGain f _ _ q = _
  rw [weightedGain,hq,he]

def commonWeight (a b c : ℝ) := a*b*c/(max a b * max a c)

theorem weight_pos {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    0 < commonWeight a b c := by unfold commonWeight; positivity

def keep (a b : ℝ) (s : Bool) := (if s then a else b) / max a b

theorem keep_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) (s : Bool) :
    keep a b s ^ n ∈ Set.Icc (0:ℝ) 1 := by
  have hn : 0 < keep a b s := by unfold keep; split <;> positivity
  refine ⟨(pow_pos hn n).le,pow_le_one₀ hn.le ?_⟩
  rw [keep,div_le_iff₀ (by positivity),one_mul]
  split <;> simp

theorem minor_power (hf : Both f) (hp : p ∈ laws (I × J)) {r : Bool → I} {s : Bool → J}
    (hr : Function.Injective r) (hs : Function.Injective s)
    {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 ≤ d)
    (haa : p (r false,s false) = a) (hbb : p (r false,s true) = b)
    (hcc : p (r true,s false) = c) (hdd : p (r true,s true) = d) (hn : 0 < n) :
    (3 + (a*d/(b*c))^n) * commonWeight a b c ^ n *
        gain f Prod.fst Prod.snd (tilted ((a*d/(b*c))^n)) ≤
      n * gain f Prod.fst Prod.snd p := by
  let X := observed (Fin n) (Prod.fst : I × J → I)
  let Y := observed (Fin n) (Prod.snd : I × J → J)
  let q := independent (Fin n) p
  have hq := independent_law (Fin n) hp
  have : NeZero n := ⟨hn.ne'⟩
  let i := fun u (_ : Fin n) => r u
  let j := fun u (_ : Fin n) => s u
  have hi : Function.Injective i := fun _ _ h => hr (congrFun h 0)
  have hj : Function.Injective j := fun _ _ h => hs (congrFun h 0)
  have he (u v : Bool) : marginal (pair X Y) q (i u,j v) = p (r u,s v)^n := by
    rw [marginal,sum_eq_single (fun _ => (r u,s v))]
    · rw [ite_eq_left (show pair X Y (fun _ => (r u,s v)) = (i u,j v) from rfl)]
      simp [q,independent]
    · intro w _ hw
      apply ite_eq_right
      intro h
      exact hw (funext fun t => Prod.ext (congrFun (congrArg Prod.fst h) t)
        (congrFun (congrArg Prod.snd h) t))
    simp
  have h := restrict_gain hf (marginal_mem (pair X Y) hq) (keep_le ha hc n)
    (keep_le ha hb n) hi hj
  unfold q at he
  simp only [he,← mul_pow] at h
  have hcut : (fun z : Bool × Bool => (keep a b z.2 * (keep a c z.1 *
      p (r z.1,s z.2))) ^ n) = fun z => commonWeight a b c ^ n *
        if z = (true,true) then (a*d/(b*c))^n else 1 := by
    funext ⟨u,v⟩
    cases u <;> cases v <;> simp only [keep,commonWeight,haa,hbb,hcc,hdd,ite_true,
      Bool.false_eq_true,ite_false,Prod.mk.injEq,and_false,false_and,mul_one,
      ← mul_pow] <;> congr 1 <;> field_simp
  rw [hcut,tilt_cost (pow_pos (weight_pos ha hb hc) n) (by positivity),
    gain_push hf.1.1 hf.1.2 Prod.fst Prod.snd _ hq] at h
  have hg := gain_power hf hp (x:=Prod.fst) (y:=Prod.snd) (fun _ _ h => h) (Fin n)
  rw [Fintype.card_fin] at hg
  exact h.trans hg

end ATG.Graphs
