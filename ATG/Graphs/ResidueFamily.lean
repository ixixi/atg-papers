module

public import ATG.Graphs.Coprime
public import Mathlib.Data.Nat.GCD.BigOperators

/-! A finite family of cyclic groups. Steps carry complementary factors, whereas frequencies
are reduced coordinatewise with no such factors. -/

@[expose] public section
noncomputable section
namespace ATG.Graphs

open Finset
open scoped Classical

variable {I : Type} [Fintype I] [DecidableEq I] {u : I → ℕ}

def otherFactors (u : I → ℕ) (i : I) := ∏ j ∈ univ.erase i, u j

theorem times_other (u : I → ℕ) (i : I) : otherFactors u i * u i = ∏ j, u j :=
  prod_erase_mul _ _ (mem_univ _)

def aggregate (u : I → ℕ) (x : ∀ i, ZMod (u i)) : ZMod (∏ i, u i) :=
  ∑ i, (otherFactors u i : ZMod (∏ i, u i)) * (x i).val

theorem aggregate_coordinate [∀ i, NeZero (u i)] (x : ∀ i, ZMod (u i)) (i : I) :
    ZMod.castHom (show u i ∣ ∏ j, u j from dvd_prod_of_mem u (mem_univ i)) (ZMod (u i))
      (aggregate u x) = (otherFactors u i : ZMod (u i)) * x i := by
  rw [aggregate,map_sum,sum_eq_single i]
  · rw [map_mul,map_natCast,map_natCast,ZMod.natCast_zmod_val]
  · intro j _ hj
    have hd : u i ∣ otherFactors u j := dvd_prod_of_mem u (mem_erase.mpr ⟨hj.symm,mem_univ _⟩)
    rw [map_mul,map_natCast,(ZMod.natCast_eq_zero_iff _ _).mpr hd,zero_mul]
  simp

theorem aggregate_bijective [∀ i, NeZero (u i)] [NeZero (∏ i, u i)]
    (hc : ∀ i j, i ≠ j → (u i).Coprime (u j)) :
    Function.Bijective (aggregate u) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,by simp [Fintype.card_pi,ZMod.card]⟩
  intro x y h
  funext i
  have hx := aggregate_coordinate x i
  rw [h,aggregate_coordinate] at hx
  have hu : IsUnit (otherFactors u i : ZMod (u i)) := by
    rw [ZMod.isUnit_iff_coprime,Nat.coprime_comm,otherFactors,Nat.coprime_prod_right_iff]
    exact fun j hj => hc i j (mem_erase.mp hj).1.symm
  exact hu.mul_left_cancel hx.symm

theorem family_shifts [∀ i, NeZero (u i)] [NeZero (∏ i, u i)] (hu : ∀ i, 2 ≤ u i)
    (hc : ∀ i j, i ≠ j → (u i).Coprime (u j)) :
    Function.Injective (fun b : I → Bool => aggregate u (fun i => bitStep (u i) (b i))) := by
  intro b c h
  have he := (aggregate_bijective hc).1 h
  funext i
  have : Fact (1 < u i) := ⟨hu i⟩
  have hi : bitStep (u i) (b i) = bitStep (u i) (c i) := congrFun he i
  cases hb : b i <;> cases hc' : c i <;> simp [bitStep,hb,hc'] at hi ⊢

theorem aggregate_phase [∀ i, NeZero (u i)] [NeZero (∏ i, u i)]
    (x : ∀ i, ZMod (u i)) (v : ZMod (∏ i, u i)) :
    phase (v * aggregate u x) = ∏ i, phase ((v.val : ZMod (u i))* x i) := by
  let M := ∏ i, u i
  have ht (i : I) : phase (v * ((otherFactors u i : ZMod (∏ i, u i)) * ((x i).val : ZMod (∏ i, u i)))) =
      phase ((v.val : ZMod (u i))* x i) := by
    have h₁ := phase_nat (m:=M) (v.val*(otherFactors u i*(x i).val))
    have h₂ := phase_nat (m:=u i) (v.val*(x i).val)
    push_cast at h₁ h₂
    rw [ZMod.natCast_zmod_val] at h₁ h₂
    rw [h₁,h₂]
    congr 1
    have hd : (M:ℂ) = (otherFactors u i:ℂ) * u i := by exact_mod_cast (times_other u i).symm
    have hp : (M:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
    apply (div_eq_div_iff hp (Nat.cast_ne_zero.mpr (NeZero.ne _))).mpr
    rw [hd]
    ring
  rw [aggregate,mul_sum]
  suffices hs : ∀ S : Finset I,
      phase (∑ i ∈ S, v * ((otherFactors u i : ZMod (∏ i, u i)) * ((x i).val : ZMod (∏ i, u i)))) =
        ∏ i ∈ S, phase ((v.val : ZMod (u i))* x i) from hs univ
  intro S
  induction S using Finset.induction_on with
  | empty => simp [phase]
  | @insert a S ha ih => rw [sum_insert ha,prod_insert ha,phase_add,ht,ih]

end ATG.Graphs
