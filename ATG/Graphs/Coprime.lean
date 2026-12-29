module

public import ATG.Graphs.Even

/-! Dual choices of coordinates in a Chinese remainder product. The frequency map is untwisted, the graph map includes two units. -/

@[expose] public section
noncomputable section
namespace ATG.Graphs

open ATG.A ATG.Types Filter Topology Real Finset Equiv
open scoped Classical

variable {m n : ℕ} [NeZero m] [NeZero n]

def combineMod (x : ZMod m × ZMod n) : ZMod (m*n) :=
  n * (x.1.val : ZMod (m*n)) + m * x.2.val

theorem crt_combine (h : m.Coprime n) (x : ZMod m × ZMod n) :
    ZMod.chineseRemainder h (combineMod x) = (n * x.1,m * x.2) := by
  rw [combineMod,map_add,map_mul,map_mul,map_natCast,map_natCast,map_natCast,map_natCast]
  ext <;> simp

theorem combine_add (h : m.Coprime n) (x y : ZMod m × ZMod n) :
    combineMod (x+y) = combineMod x + combineMod y := by
  apply (ZMod.chineseRemainder h).injective
  rw [map_add,crt_combine h,crt_combine h,crt_combine h]
  simp [mul_add]

theorem combine_injective (h : m.Coprime n) : Function.Injective (combineMod (m:=m) (n:=n)) := by
  intro x y he
  have hu : IsUnit (n : ZMod m) := (ZMod.isUnit_iff_coprime _ _).mpr h.symm
  have hv : IsUnit (m : ZMod n) := (ZMod.isUnit_iff_coprime _ _).mpr h
  have hh := congrArg (ZMod.chineseRemainder h) he
  rw [crt_combine,crt_combine] at hh
  exact Prod.ext (hu.mul_left_cancel (congrArg Prod.fst hh))
    (hv.mul_left_cancel (congrArg Prod.snd hh))

theorem combine_bijective (h : m.Coprime n) : Function.Bijective (combineMod (m:=m) (n:=n)) :=
  (Fintype.bijective_iff_injective_and_card _).mpr ⟨combine_injective h, by simp [ZMod.card]⟩

theorem phase_combine (h : m.Coprime n) (x : ZMod m × ZMod n) (v : ZMod (m*n)) :
    phase (v * combineMod x) = phase ((ZMod.chineseRemainder h v).1 * x.1) *
      phase ((ZMod.chineseRemainder h v).2 * x.2) := by
  have he : ZMod.chineseRemainder h v = ((v.val : ZMod m),(v.val : ZMod n)) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val v,map_natCast]
    rfl
  rw [he,combineMod,mul_add,phase_add]
  have hm : (m:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  have hn : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  have h₁ : phase (v * ((n : ZMod (m*n)) * (x.1.val : ZMod (m*n)))) = phase ((v.val : ZMod m)*x.1) := by
    have he := phase_nat (m:=m*n) (v.val*(n*x.1.val))
    have ht := phase_nat (m:=m) (v.val*x.1.val)
    push_cast at he ht
    rw [ZMod.natCast_zmod_val] at he ht
    rw [he,ht]
    congr 1
    field_simp
  have h₂ : phase (v * ((m : ZMod (m*n)) * (x.2.val : ZMod (m*n)))) = phase ((v.val : ZMod n)*x.2) := by
    have he := phase_nat (m:=m*n) (v.val*(m*x.2.val))
    have ht := phase_nat (m:=n) (v.val*x.2.val)
    push_cast at he ht
    rw [ZMod.natCast_zmod_val] at he ht
    rw [he,ht]
    congr 1
    field_simp
  exact congrArg₂ (· * ·) h₁ h₂

end ATG.Graphs
