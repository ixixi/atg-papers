module

public import ATG.B.Blocks
import Mathlib.Tactic.FieldSimp

/-! Binary layers above ternary cycles. Erase the constant positions to
realize the same incidence graph on fewer independent samples. -/
@[expose] public section
noncomputable section

namespace ATG.B.Mixed

open ATG.Types Finset Ternary Blocks
open scoped Classical

variable {n m t b k : ℕ} {x y z : ℝ}

def restricted (b : ℕ) (w : Word m) : Prop := ∀ j : Fin m, j.val < b → w j ≠ 2

theorem put_restricted {a : Letter} (ha : a ≠ 2) {w : Word m} (hw : restricted b w) :
    restricted (b+1) (put a w) := by
  intro j hj
  cases j using Fin.cases
  · simpa [put] using ha
  · rename_i j
    simpa [put] using hw j (by simpa using hj)

theorem mixed_routes (b k n : ℕ) (h : 2^(b+1) ≤ n) (h' : n ≤ 2^b*3^(k+1))
    (a c : Letter) (ha : a ≠ 2) (hc : c ≠ 2) (hac : a ≠ c) :
    ∃ u, Route u n (put a (origin (k+b))) (put c (origin (k+b))) ∧
      ∀ i, restricted b (u i) := by
  induction b generalizing n a c with
  | zero =>
    obtain ⟨w,hw⟩ := routes k n h (by simpa using h') a c hac
    exact ⟨w,hw,fun _ j hj => by omega⟩
  | succ b ih =>
    rw [Nat.pow_succ] at h
    rw [Nat.pow_succ 2 b,mul_right_comm] at h'
    obtain ⟨u,hu,hu'⟩ := ih (n/2) (by omega) (by omega) 0 1 (by decide) (by decide) (by decide)
    obtain ⟨v,hv,hv'⟩ := ih (n-n/2) (by omega) (by omega) 1 0 (by decide) (by decide) (by decide)
    have h0 : put 0 (origin (k+b)) = origin (k+b+1) := by
      funext i
      cases i using Fin.cases <;> simp [put,origin]
    have hr := route_join (route_put hu a) (route_put hv c)
      (change_head hac _) (fun _ _ e => hac (put_inj e).1)
    rw [show n/2+(n-n/2) = n by omega,h0] at hr
    refine ⟨_,hr,?_⟩
    intro i
    unfold join
    split
    · exact put_restricted ha (hu' _)
    · exact put_restricted hc (hv' _)

theorem mixed_cycle [NeZero n] (hk : 1 ≤ k) (h : 2^(b+1) ≤ n) (h' : n ≤ 2^b*3^k) :
    ∃ w : Fin n → Word (k+b), Function.Injective w ∧ (∀ i, Near (w i) (w (i+1))) ∧
      ∀ i, restricted b (w i) := by
  cases k with
  | zero => omega
  | succ k =>
    rw [Nat.succ_add]
    obtain ⟨u,hu,hu'⟩ := mixed_routes b k n h h' 0 1 (by decide) (by decide) (by decide)
    refine ⟨fun i => u i.val,fun i j e => Fin.ext (hu.inj i i.isLt j j.isLt e),?_,fun i => hu' i⟩
    cases n with
    | zero => exact (hu.pos.false).elim
    | succ n =>
      intro i
      dsimp only
      rw [Fin.val_add_one]
      split
      · subst i
        rw [Fin.val_last,hu.start,show n = n+1-1 by omega]
        exact hu.finish.symm ▸ change_head (by decide : (1:Letter) ≠ 0) _
      · have := Fin.val_last n
        exact hu.step _ (by omega)

/-- Positions that always carry (false,true) on retained pairs. -/
def omitted (hb : b ≤ m) : Finset (Fin (m*3)) :=
  univ.image (fun j : Fin b => finProdFinEquiv (j.castLE hb,(2 : Letter)))

theorem omitted_card (hb : b ≤ m) : #(omitted hb) = b := by
  unfold omitted
  rw [card_image_of_injective,card_univ,Fintype.card_fin]
  intro i j hij
  exact Fin.ext (congrArg (fun p : Fin m × Letter => p.1.val) (finProdFinEquiv.injective hij))

theorem omitted_bit (hb : b ≤ m) {w : Word m} (hw : restricted b w)
    (i : Fin (m*3)) (hi : i ∈ omitted hb) : marks w i = false := by
  obtain ⟨j,_,rfl⟩ := mem_image.mp hi
  simp [mark_at,Ne.symm (hw (j.castLE hb) j.isLt)]

def proj (f : Fin t → Fin m) (u : Cycle.Word m) : Cycle.Word t := u ∘ f

theorem retained (D : Finset (Fin m)) (h : t + #D = m) :
    ∃ f : Fin t → Fin m, Function.Injective f ∧ univ.image f = Dᶜ := by
  have hc : Fintype.card (Fin t) = Fintype.card ↥(Dᶜ) := by
    rw [Fintype.card_fin,Fintype.card_coe,Finset.card_compl,Fintype.card_fin]
    omega
  let e := Fintype.equivOfCardEq hc
  refine ⟨fun i => (e i).val, Subtype.val_injective.comp e.injective,?_⟩
  ext i
  constructor
  · intro hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact (e j).property
  · intro hi
    obtain ⟨j,hj⟩ := e.surjective ⟨i,hi⟩
    exact mem_image.mpr ⟨j,mem_univ _,congrArg Subtype.val hj⟩

theorem proj_injective {D : Finset (Fin m)} {f : Fin t → Fin m} (hf : univ.image f = Dᶜ)
    {L : Fin n → Cycle.Word m} (hL : Function.Injective L) {a : Bool}
    (hd : ∀ i, ∀ j ∈ D, L i j = a) : Function.Injective (proj f ∘ L) := by
  intro i j he
  apply hL
  funext p
  by_cases hp : p ∈ D
  · rw [hd _ _ hp,hd _ _ hp]
  have hmem : p ∈ univ.image f := hf.symm ▸ (mem_compl.mpr hp)
  obtain ⟨l,_,rfl⟩ := mem_image.mp hmem
  exact congrFun he l

theorem factor {D : Finset (Fin m)} {f : Fin t → Fin m} (hi : Function.Injective f)
    (hf : univ.image f = Dᶜ) {u v : Cycle.Word m}
    (hu : ∀ j ∈ D, u j = false) (hv : ∀ j ∈ D, v j = true) :
    Cycle.iid m z x y (u,v) = y^#D * Cycle.iid t z x y (proj f u,proj f v) := by
  let g := fun j => Cycle.cell z x y (u j) (v j)
  change (∏ j, g j) = _ * (∏ i, g (f i))
  rw [← prod_mul_prod_compl D,← hf,prod_image hi.injOn]
  congr 1
  rw [prod_congr (rfl : D = _) (g := fun _ => y) (fun j hj => by simp [g,hu j hj,hv j hj,Cycle.cell]),
    prod_const]

variable [NeZero n] {L R : Fin n → Cycle.Word t}

/-- The labels in cyclic order determine the target law. -/
def edge (L R : Fin n → Cycle.Word t) (s : Fin n × Bool) :=
  (L (if s.2 then s.1+1 else s.1),R s.1)

def target (L R : Fin n → Cycle.Word t) (p : Cycle.Word t × Cycle.Word t) : ℝ :=
  if p ∈ Set.range (edge L R) then ((2:ℝ)*n)⁻¹ else 0

theorem target_mem (hn : 3 ≤ n) (hL : Function.Injective L) (hR : Function.Injective R) :
    target L R ∈ laws (Cycle.Word t × Cycle.Word t) := by
  have hi : Function.Injective (edge L R) := by
    rintro ⟨i,b⟩ ⟨j,c⟩ he
    have he' := hR (show R i = R j from congrArg Prod.snd he)
    subst j
    have hh := hL (show L (if b then i+1 else i) = L (if c then i+1 else i) from congrArg Prod.fst he)
    cases b <;> cases c <;> simp_all [Cycle.successor_ne hn i,Ne.symm (Cycle.successor_ne hn i)]
  constructor
  · intro u
    unfold target
    split <;> positivity
  · have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    rw [← Fintype.sum_of_injective (edge L R) hi (fun _ => ((2:ℝ)*n)⁻¹)
      (target L R) (fun u hu => by simp [target,hu]) (fun s => by simp [target])]
    rw [sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,nsmul_eq_mul]
    push_cast
    field_simp

theorem project_filter (hn : 3 ≤ n) {w : Fin n → Word m} (hw : Function.Injective w)
    (h : ∀ i, Near (w i) (w (i+1))) (hb : b ≤ m) (ht : t+b = m*3)
    (hr : ∀ i, restricted b (w i)) (hy : 0 < y) (z x : ℝ) :
    ∃ L R : Fin n → Cycle.Word t, Function.Injective L ∧ Function.Injective R ∧
    ∀ p, Cycle.iid t z x y p * keep L p.1 * keep R p.2 =
      (2*n * (x^m*z*y^(t-m-1))) * target L R p := by
  obtain ⟨f,hi,hf⟩ := retained (t := t) (omitted hb) (by rw [omitted_card,ht])
  have hl : ∀ i, ∀ j ∈ omitted hb, left w i j = false := fun i => omitted_bit hb (hr i)
  have hr' : ∀ i, ∀ j ∈ omitted hb, right w i j = true := by
    intro i j hj
    simp [right,holes,omitted_bit hb (hr _) j hj]
  let L := proj f ∘ left w
  let R := proj f ∘ right w
  have hL : Function.Injective L := proj_injective hf (left_injective hw) hl
  have hR : Function.Injective R := proj_injective hf (right_injective hn hw h) hr'
  refine ⟨L,R,hL,hR,?_⟩
  intro p
  have hfactor (i j : Fin n) :
      Cycle.iid (m*3) z x y (left w i,right w j) = y^b * Cycle.iid t z x y (L i,R j) := by
    simpa only [omitted_card,L,R,Function.comp_apply] using factor (z := z) (x := x) (y := y) hi hf (hl i) (hr' j)
  have hm : 0 < m := by
    obtain ⟨i,_⟩ := h 0
    exact Nat.zero_lt_of_lt i.isLt
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hy' : y^b ≠ 0 := (pow_pos hy _).ne'
  by_cases hp : p ∈ Set.range (edge L R)
  · obtain ⟨s,rfl⟩ := hp
    have hpair : Cycle.iid t z x y (edge L R s) = x^m*z*y^(t-m-1) := by
      apply mul_left_cancel₀ hy'
      rw [show y^b * Cycle.iid t z x y (edge L R s) =
          Cycle.iid (m*3) z x y (pair w s) from (hfactor _ _).symm,
        pair_iid h,mul_left_comm,← pow_add,show b+(t-m-1)=2*m-1 by omega]
    have hl' : keep L (edge L R s).1 = 1 := by simp [keep,edge]
    have hr'' : keep R (edge L R s).2 = 1 := by simp [keep,edge]
    rw [hl',hr'',hpair]
    simp only [target,Set.mem_range_self,ite_true,mul_one]
    field_simp
  rw [target,ite_eq_right hp,mul_zero]
  by_cases hl' : p.1 ∈ Set.range L
  · by_cases hr'' : p.2 ∈ Set.range R
    · obtain ⟨i,hli⟩ := hl'
      obtain ⟨j,hrj⟩ := hr''
      have he : (L i,R j) = p := Prod.ext hli hrj
      have h0 : w i ≠ w j := fun e => hp ⟨(j,false),by simpa [edge,hw e] using he⟩
      have h1 : w i ≠ w (j+1) := fun e => hp ⟨(j,true),by simpa [edge,hw e] using he⟩
      have hz' : Cycle.iid t z x y (L i,R j) = 0 := by
        apply mul_left_cancel₀ hy'
        rw [← hfactor,left,right,forbidden (h j) h0 h1,mul_zero]
      rw [← he,hz',zero_mul,zero_mul]
    · simp [keep,hr'']
  · simp [keep,hl']

theorem mixed_sharp (hn : 3 ≤ n) (hk : 1 ≤ k) (h : 2^(b+1) ≤ n) (h' : n ≤ 2^b*3^k)
    (ht : t = 2*b+3*k) (hz : 0 < z) (hx : 0 < x) (hy : 0 < y) (hs : z+x+y = 1) :
    ∃ L R : Fin n → Cycle.Word t, Function.Injective L ∧ Function.Injective R ∧
    target L R ∈ laws (Cycle.Word t × Cycle.Word t) ∧
    (∀ p, Cycle.iid t z x y p * keep L p.1 * keep R p.2 =
      (2*n * (x^(k+b)*z*y^(t-(k+b)-1))) * target L R p) ∧
    value Prod.fst Prod.snd (target L R) (Cycle.iid t z x y) =
      2*n * (x^(k+b)*z*y^(t-(k+b)-1)) := by
  obtain ⟨w,hw,hw',hr⟩ := mixed_cycle hk h h'
  obtain ⟨L,R,hL,hR,he⟩ := project_filter (t := t) hn hw hw' (by omega) (by omega) hr hy z x
  have hq := target_mem hn hL hR
  refine ⟨L,R,hL,hR,hq,he,?_⟩
  have hp : 0 < n := by omega
  apply deterministic_value (Cycle.iid_mem t hz.le hx.le hy.le hs) hq
    (a := keep L) (b := keep R) _ _ (by positivity) he
  all_goals intro u; unfold keep; split <;> simp

theorem thirty_six : 2^(2+1) ≤ 36 ∧ 36 ≤ 2^2*3^2 ∧ 2*2+3*2 = 10 ∧
    3*Nat.clog 3 36 = 12 ∧ 2*36 = 72 ∧ 10-(2+2)-1 = 5 := by decide

end ATG.B.Mixed
