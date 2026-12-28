module

public import ATG.B.Crown
import Mathlib.Tactic.FieldSimp

/-! Exact scaling for a fixed crown with arbitrary label sizes. -/
@[expose] public section
noncomputable section
namespace ATG.B.Crown

open Finset ATG.B.Cycle Mixed ATG.Types
open scoped Classical

variable {t n : ℕ} [NeZero n] {L R : Fin n → Word t} {P : Law}

def leftFactor (P : Law) (u : Word t) := (P.x/P.z)^#(ones u)
def rightFactor (P : Law) (v : Word t) := (P.y/P.z)^(t-#(zeros v))

theorem left_pos (P : Law) (u : Word t) : 0 < leftFactor P u :=
  pow_pos (div_pos P.hx P.hz) _

theorem right_pos (P : Law) (v : Word t) : 0 < rightFactor P v :=
  pow_pos (div_pos P.hy P.hz) _

theorem factorize {u v : Word t} (e : ones u ⊆ zeros v) (P : Law) :
    iid t P.z P.x P.y (u,v) = P.z^t * leftFactor P u * rightFactor P v := by
  have h := card_le_card e
  have ht := card_le_univ (zeros v)
  rw [Fintype.card_fin] at ht
  rw [mass_eq e,mass,leftFactor,rightFactor,div_pow,div_pow]
  have hz := P.hz
  field_simp
  rw [show P.z^t = P.z^#(ones u) * P.z^(t-#(zeros v)) *
    P.z^(t-#(ones u)-(t-#(zeros v))) by rw [←pow_add,←pow_add]; congr 1; omega]
  ring

theorem tied {a b : Fin n → ℝ} {s : ℝ} (hs : 0 < s)
    (h : ∀ i j, i=j ∨ i=j+1 → a i * b j = s) (i j : Fin n) : a i * b j = s := by
  have eq (q : Fin n) : a (q+1) = a q := by
    have e := h q q (.inl rfl)
    have hn := right_ne_zero_of_mul (e.trans_ne hs.ne')
    exact mul_right_cancel₀ hn ((h _ q (.inr rfl)).trans e.symm)
  have all (q : Fin n) : a q = a 0 := by
    suffices ∀ l : ℕ, ∀ h : l < n, a ⟨l,h⟩ = a 0 by exact this _ q.isLt
    intro l h
    induction l with
    | zero => rfl
    | succ l ih =>
      have hv : (⟨l+1,h⟩ : Fin n) = (⟨l,by omega⟩ : Fin n)+1 := by
        cases n with
        | zero => omega
        | succ n =>
          apply Fin.ext
          rw [Fin.val_add_one]
          split
          · rename_i he
            have := congrArg Fin.val he
            simp at this
            omega
          · rfl
      rw [hv,eq,ih]
  rw [(all i).trans (all j).symm,h _ _ (.inl rfl)]

theorem exact_scaling (hn : 3 ≤ n) (hl : Function.Injective L) (hr : Function.Injective R)
    (hinc : Inc (ones ∘ L) (zeros ∘ R)) (P : Law) :
    ∃ i j, (∀ a, leftFactor P (L i) ≤ leftFactor P (L a)) ∧
      (∀ b, rightFactor P (R j) ≤ rightFactor P (R b)) ∧
      value Prod.fst Prod.snd (target L R) (iid t P.z P.x P.y) =
        2*n * P.z^t * leftFactor P (L i) * rightFactor P (R j) := by
  obtain ⟨i,_,hi⟩ := exists_min_image univ (fun a => leftFactor P (L a)) univ_nonempty
  obtain ⟨j,_,hj⟩ := exists_min_image univ (fun b => rightFactor P (R b)) univ_nonempty
  refine ⟨i,j,fun a => hi a (mem_univ _),fun b => hj b (mem_univ _),?_⟩
  let A := leftFactor P (L i)
  let B := rightFactor P (R j)
  let s := 2*n*P.z^t*A*B
  let a := fun u => if u ∈ Set.range L then A / leftFactor P u else 0
  let b := fun u => if u ∈ Set.range R then B / rightFactor P u else 0
  have hA : 0 < A := left_pos P _
  have hB : 0 < B := right_pos P _
  have hv : Valid a := by
    intro u
    unfold a
    split
    · rename_i he
      obtain ⟨p,rfl⟩ := he
      exact ⟨(div_pos hA (left_pos P _)).le,(div_le_one (left_pos P _)).mpr (hi p (mem_univ _))⟩
    · simp
  have hw : Valid b := by
    intro u
    unfold b
    split
    · rename_i he
      obtain ⟨p,rfl⟩ := he
      exact ⟨(div_pos hB (right_pos P _)).le,(div_le_one (right_pos P _)).mpr (hj p (mem_univ _))⟩
    · simp
  have hvn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hz := P.hz
  have hs : 0 < s := by unfold s; positivity
  have hp := iid_mem t P.hz.le P.hx.le P.hy.le P.total
  have hq := target_mem hn hl hr
  have law (u) : iid t P.z P.x P.y u * a u.1 * b u.2 = s * target L R u := by
    by_cases he : u.1 ∈ Set.range L ∧ u.2 ∈ Set.range R
    · obtain ⟨⟨p,hp'⟩,⟨q,hq'⟩⟩ := he
      rw [← show (L p,R q) = u from Prod.ext hp' hq',target_apply hl hr]
      split
      · rename_i e
        rw [factorize ((hinc p q).mpr e)]
        simp only [a,b,Set.mem_range_self,ite_true]
        have h₁ := left_pos P (L p)
        have h₂ := right_pos P (R q)
        unfold s
        field_simp
      · rename_i ne
        have hz' : iid t P.z P.x P.y (L p,R q) = 0 := by
          by_contra e
          exact ne ((hinc p q).mp ((support P.hz P.hx P.hy _ _).mp e))
        rw [hz',zero_mul,zero_mul,mul_zero]
    have h' : u ∉ Set.range (edge L R) := by
      rintro ⟨x,rfl⟩
      exact he ⟨⟨_,rfl⟩,⟨_,rfl⟩⟩
    rw [target,ite_eq_right h',mul_zero]
    unfold a b
    split_ifs <;> simp_all
  have valid : s ∈ feasible Prod.fst Prod.snd (target L R) (iid t P.z P.x P.y) := by
    refine ⟨⟨hs.le,?_⟩,a,b,hv,hw,law⟩
    have he : (∑ u, iid t P.z P.x P.y u * a u.1 * b u.2) = s := by
      simp only [law,←mul_sum,hq.2,mul_one]
    rw [← he,← hp.2]
    apply sum_le_sum
    intro u _
    exact (mul_le_of_le_one_right (mul_nonneg (hp.1 _) (hv _).1) (hw _).2).trans
      (mul_le_of_le_one_right (hp.1 _) (hv _).2)
  let opt := value Prod.fst Prod.snd (target L R) (iid t P.z P.x P.y)
  have lb : s ≤ opt := (optimum _ _ _ _).2 valid
  refine le_antisymm ?_ lb
  obtain ⟨_,c,e,hc,he,eq⟩ := (optimum Prod.fst Prod.snd (target L R)
    (iid t P.z P.x P.y)).1
  have eq' (p q : Fin n) (h : p=q ∨ p=q+1) :
      (P.z^t * leftFactor P (L p) * c (L p)) * (rightFactor P (R q) * e (R q)) =
        opt/(2*n) := by
    have h' := eq (L p,R q)
    rw [target_apply hl hr,ite_eq_left h,factorize ((hinc _ _).mpr h)] at h'
    rw [div_eq_mul_inv,← show _ = opt * ((2:ℝ)*n)⁻¹ from h']
    ring
  have h' := tied (a := fun p => P.z^t * leftFactor P (L p) * c (L p))
    (b := fun q => rightFactor P (R q) * e (R q))
    (div_pos (hs.trans_le lb) (by positivity : (0:ℝ) < 2*n)) eq' i j
  change opt ≤ 2*n * P.z^t * A * B
  calc
    opt = (P.z^t * A * c (L i)) * (B * e (R j)) * (2*n) := by
      rw [h',div_mul_cancel₀ _ (by positivity)]
    _ ≤ (P.z^t*A*1)*(B*1)*(2*n) := by
      have := (hc (L i)).1
      have := (he (R j)).1
      gcongr
      · exact (hc _).2
      · exact (he _).2
    _ = _ := by ring

theorem possible (hn : 3 ≤ n) (P : Law) :
    t ∈ sizes P n ↔ ∃ S T : Fin n → Finset (Fin t), Inc S T := by
  constructor
  · rintro ⟨s,hs,w⟩
    obtain ⟨S,T,h,_⟩ := win_upper hs w
    exact ⟨S,T,h⟩
  rintro ⟨S,T,h⟩
  let L := fun i j => decide (j ∈ S i)
  let R := fun i j => decide (j ∉ T i)
  have hl (i) : ones (L i) = S i := by ext; simp [ones,L]
  have hr (i) : zeros (R i) = T i := by ext; simp [zeros,R]
  have hinj : Function.Injective L := fun i j e => left_le hn h (by rw [←hl i,e,hl])
  have hinj' : Function.Injective R := fun i j e => right_le hn h (by rw [←hr i,e,hr])
  obtain ⟨i,j,_,_,he⟩ := exact_scaling hn hinj hinj'
    (by simpa [Inc,Function.comp_def,hl,hr] using h) P
  refine ⟨_,?_,inferInstance,L,R,hinj,hinj',(optimum _ _ _ _).1⟩
  rw [he]
  exact mul_pos (mul_pos (mul_pos (by positivity) (pow_pos P.hz _)) (left_pos P _)) (right_pos P _)

end ATG.B.Crown
