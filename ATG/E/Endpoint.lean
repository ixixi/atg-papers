module

public import ATG.E.Interpolation

/-! Complete one-line tests. Endpoints are indexed, so ties are harmless. -/

@[expose] public section

namespace ATG.Projective
open Finset
noncomputable section

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
variable {A : Type} [Fintype A]

def mass (U : A → F) (s : A → ℕ) : F := ∑ i, U i * s i

def endpoint (U V : A → F) (p : A × Bool) := if p.2 then U p.1 else V p.1

def Cheapest (U V : A → F) (C : Finset (A × Bool)) (B : F) : Prop :=
  C.card = Fintype.card A + 1 ∧
  (∀ p ∈ C, endpoint U V p ≤ B) ∧ (∃ p ∈ C, endpoint U V p = B) ∧
  ∀ p ∉ C, B ≤ endpoint U V p

def Sorts (U V : A → F) : Prop :=
  ∀ C B, Cheapest U V C B → (∑ i, V i) ≤ ∑ p ∈ C, endpoint U V p

theorem cheapest_exists [Nonempty A] (U V : A → F) : ∃ C B, Cheapest U V C B := by
  classical
  let k := Fintype.card A + 1
  let e := endpoint U V
  have hk : k ≤ (univ : Finset (A × Bool)).card := by
    have : 0 < Fintype.card A := Fintype.card_pos
    simp [k,Fintype.card_prod]; omega
  obtain ⟨C,hC,hmin⟩ := exists_min_image (powersetCard k univ)
    (fun s => ∑ i ∈ s, e i) (powersetCard_nonempty.mpr hk)
  have hc := (mem_powersetCard.mp hC).2
  obtain ⟨p,hp,hmax⟩ := exists_max_image C e (card_pos.mp (hc.symm ▸ Nat.succ_pos _))
  refine ⟨C,e p,hc,hmax,⟨p,hp,rfl⟩,fun q hq => ?_⟩
  have hq' : q ∉ C.erase p := fun h => hq (mem_erase.mp h).2
  have hh := hmin (insert q (C.erase p)) (mem_powersetCard.mpr ⟨subset_univ _,by
    rw [card_insert_of_notMem hq',card_erase_of_mem hp,hc]; rfl⟩)
  rw [sum_insert hq',← sum_erase_add C e hp,add_comm (e q)] at hh
  exact le_of_add_le_add_left hh

def deviation (U V B : F) : F := |min U (max B V) - B|

variable [DecidableEq A]

def bothEnds (C : Finset (A × Bool)) :=
  univ.filter fun i => (i,false) ∈ C ∧ (i,true) ∈ C

def noEnds (C : Finset (A × Bool)) :=
  univ.filter fun i => (i,false) ∉ C ∧ (i,true) ∉ C

theorem endpoint_count {C : Finset (A × Bool)} (hc : C.card = Fintype.card A + 1) :
    (bothEnds C).card = (noEnds C).card + 1 := by
  have h (i : A) :
      (∑ j, if (i,j) ∈ C then 1 else 0) + unitList (noEnds C) i =
      1 + unitList (bothEnds C) i := by
    simp only [Fintype.sum_bool]
    by_cases a : (i,false) ∈ C <;> by_cases b : (i,true) ∈ C <;>
      simp [unitList,bothEnds,noEnds,a,b]
  have he := Finset.sum_congr (s₁ := univ) rfl (fun i _ => h i)
  rw [sum_add_distrib,sum_add_distrib,← Fintype.sum_prod_type'] at he
  simp [unitList,hc] at he
  omega

set_option maxHeartbeats 600000 in
theorem endpoint_cost {U V : A → F} (h : V ≤ U) {C : Finset (A × Bool)} {B : F}
    (hc : Cheapest U V C B) :
    (∑ p ∈ C, endpoint U V p) - ∑ i, V i =
      mass U (unitList (bothEnds C)) - mass V (unitList (noEnds C)) ∧
    (∑ p ∈ C, endpoint U V p) - ∑ i, V i = B - ∑ i, deviation (U i) (V i) B := by
  have hm : (∑ p ∈ C, endpoint U V p) =
      ∑ i, ∑ j, if (i,j) ∈ C then endpoint U V (i,j) else 0 := by
    rw [← Fintype.sum_prod_type',← sum_filter]
    simp
  have hn : (∑ p ∈ C, B) = B + ∑ _ : A, B := by
    simp [hc.1,add_mul,add_comm]
  have hn' : (∑ p ∈ C, B) = ∑ i, ∑ j, if (i,j) ∈ C then B else 0 := by
    rw [← Fintype.sum_prod_type',← sum_filter]; simp
  have ha (i : A) :
      (∑ j, if (i,j) ∈ C then endpoint U V (i,j) else 0) - V i =
        U i * (unitList (bothEnds C) i : F) - V i * unitList (noEnds C) i ∧
      (∑ j, if (i,j) ∈ C then endpoint U V (i,j) else 0) - V i =
        ((∑ j, if (i,j) ∈ C then B else 0) - B) - deviation (U i) (V i) B := by
    have hi := h i
    have ht : (i,true) ∈ C → U i ≤ B := hc.2.1 (i,true)
    have hf : (i,false) ∈ C → V i ≤ B := hc.2.1 (i,false)
    have ht' : (i,true) ∉ C → B ≤ U i := hc.2.2.2 (i,true)
    have hf' : (i,false) ∉ C → B ≤ V i := hc.2.2.2 (i,false)
    simp only [Fintype.sum_bool]
    by_cases a : (i,false) ∈ C <;> by_cases b : (i,true) ∈ C
    · simp [a,b,endpoint,unitList,bothEnds,noEnds,deviation,max_eq_left (hf a),
        min_eq_left (ht b),abs_of_nonpos (sub_nonpos.mpr (ht b))]
    · simp [a,b,endpoint,unitList,bothEnds,noEnds,deviation,max_eq_left (hf a),
        min_eq_right (ht' b)]
    · have he : U i = B := le_antisymm (ht b) (le_trans (hf' a) hi)
      have he' : V i = B := le_antisymm (he ▸ hi : V i ≤ B) (hf' a)
      simp [a,b,endpoint,unitList,bothEnds,noEnds,deviation,he,he']
    · simp [a,b,unitList,bothEnds,noEnds,deviation,max_eq_right (hf' a),
        min_eq_right hi,abs_of_nonneg (sub_nonneg.mpr (hf' a))]
      ring
  constructor
  · rw [hm,mass,mass,← sum_sub_distrib,← sum_sub_distrib]
    exact sum_congr rfl fun i _ => (ha i).1
  · have hh := Finset.sum_congr (s₁ := univ) rfl (fun i _ => (ha i).2)
    simp only [sum_sub_distrib, ← hm, ← hn', hn] at hh
    simpa using hh

variable {K : Type*} [Field K] {D : A → Plane K} {U V : A → F}

theorem interval_bound (hn : ∀ i, D i ≠ 0)
    (hd : ∀ a b, a ≠ b → bracket (D a) (D b) ≠ 0)
    (h : V ≤ U) {B : F} (hb : (∑ i, deviation (U i) (V i) B) ≤ B)
    {s t : A → ℕ} (ht : Realizes K D s t) : mass V t ≤ mass U s := by
  obtain ⟨hl,hst⟩ := alphabet_losses hn hd ht
  let L := (∑ i, (s i : F)) - ∑ i, (t i : F)
  have hl' : 0 ≤ L := sub_nonneg.mpr (by simpa using (Nat.cast_le (α := F)).mpr hl)
  let X := fun i => min (U i) (max B (V i))
  have he (i : A) : B * (s i : F) - B * (t i : F) - deviation (U i) (V i) B * L ≤
      U i * s i - V i * t i := by
    have ha := (Nat.cast_le (α := F)).mpr (hst i).1
    have hc := (Nat.cast_le (α := F)).mpr (hst i).2
    push_cast at ha hc
    have hk : |(s i : F) - t i| ≤ L := by
      unfold L
      rw [abs_le]
      constructor <;> linarith
    have hh := (neg_le_abs ((X i - B) * ((s i : F) - t i))).trans
      ((abs_mul ..).le.trans (mul_le_mul_of_nonneg_left hk (abs_nonneg _)))
    change B * (s i : F) - B * (t i : F) - |X i - B| * L ≤ _
    have hs' := mul_le_mul_of_nonneg_right (show X i ≤ U i from min_le_left ..)
      (Nat.cast_nonneg (α := F) (s i))
    have ht' := mul_le_mul_of_nonneg_right (show V i ≤ X i from
      le_min (h i) (le_max_right ..)) (Nat.cast_nonneg (α := F) (t i))
    linarith only [hh,hs',ht']
  have hh := sum_le_sum (s := univ) fun i _ => he i
  simp only [sum_sub_distrib, ← mul_sum, ← sum_mul, ← mul_sub] at hh
  have hx := mul_le_mul_of_nonneg_right hb hl'
  unfold mass L at *
  linarith

theorem sorted_bound (hn : ∀ i, D i ≠ 0)
    (hd : ∀ a b, a ≠ b → bracket (D a) (D b) ≠ 0)
    (h : V ≤ U) (hcost : Sorts U V)
    {s t : A → ℕ} (ht : Realizes K D s t) : mass V t ≤ mass U s := by
  cases isEmpty_or_nonempty A with
  | inl => simp [mass]
  | inr =>
    obtain ⟨C,B,hc⟩ := cheapest_exists U V
    exact interval_bound hn hd h (B := B)
      (by linarith only [(endpoint_cost h hc).2,hcost C B hc]) ht

theorem sorted_iff (hn : ∀ i, D i ≠ 0)
    (hd : ∀ a b, a ≠ b → bracket (D a) (D b) ≠ 0) (h : V ≤ U) :
    Sorts U V ↔ ∀ s t, Realizes K D s t → mass V t ≤ mass U s := by
  refine ⟨fun _ _ _ => sorted_bound hn hd h ‹_›,fun hall C B hc => ?_⟩
  have hh := hall _ _ (interpolate_move hd (endpoint_count hc.1))
  linarith only [hh,(endpoint_cost h hc).1]

theorem center_iff (hn : ∀ i, D i ≠ 0)
    (hd : ∀ a b, a ≠ b → bracket (D a) (D b) ≠ 0) (h : V ≤ U)
    {C : Finset (A × Bool)} {B : F} (hc : Cheapest U V C B) :
    (∑ i, deviation (U i) (V i) B) ≤ B ↔ Sorts U V :=
  ⟨fun hb => (sorted_iff hn hd h).mpr fun _ _ => interval_bound hn hd h hb,
    fun hs => by linarith only [(endpoint_cost h hc).2,hs C B hc]⟩

end
end ATG.Projective
