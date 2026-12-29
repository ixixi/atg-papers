module

public import ATG.Graphs.Components

/-! A capacity estimate on the complete rectangle spanned by two
observations. -/

@[expose] public section
noncomputable section
namespace ATG.Graphs

open ATG.A Finset Real
open scoped Classical

variable {E I J : Type} [Fintype E] {x : E → I} {y : E → J}

theorem complete_volume (hi : Function.Injective (pair x y)) (h : Complete x y) :
    volume x * volume y = Fintype.card E := by
  let p : E → ↥(univ.image x) × ↥(univ.image y) := fun e =>
    (⟨x e,mem_image_of_mem _ (mem_univ _)⟩,⟨y e,mem_image_of_mem _ (mem_univ _)⟩)
  have hp : Function.Bijective p := by
    constructor
    · intro e d he
      exact hi (Prod.ext (congrArg (fun t => t.1.val) he) (congrArg (fun t => t.2.val) he))
    rintro ⟨⟨i,hi⟩,⟨j,hj⟩⟩
    obtain ⟨e,_,rfl⟩ := mem_image.mp hi
    obtain ⟨d,_,rfl⟩ := mem_image.mp hj
    obtain ⟨k,hk,hl⟩ := h e d
    exact ⟨k,Prod.ext (Subtype.ext hk) (Subtype.ext hl)⟩
  have hh := Fintype.card_of_bijective hp
  rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_coe] at hh
  exact hh.symm

variable [Fintype I] [Fintype J] [Nonempty E] {f : Evaluation}

theorem capacity (hf : Both f) (x : E → I) (y : E → J) :
    fee f x y ≤ extent x + extent y := by
  let U := univ.image x
  let c := fun _ : E => ()
  let e : U ≃ Fin (volume x) := Fintype.equivFinOfCardEq (Fintype.card_coe _)
  let p := fun d => (d,e ⟨x d,mem_image_of_mem _ (mem_univ _)⟩)
  have hh : f (edges x y) ≤ f (edges c y) * (volume x : ℝ)^(2/3:ℝ) := by
    rw [← edges_wire hf.1.1 hf.1.2 c y]
    refine edges_le hf.1.1.1 _ _ x y p ?_ (fun _ _ h => h)
    intro d a h
    exact congrArg Subtype.val (e.injective (congrArg Prod.snd h))
  have hy : fee f c y = extent y := by
    rw [← fee_reverse,star_price hf.2.1 _ _ (fun _ _ => rfl)]
  have hx := volume_pos x
  have hs := log_le_log (edges_pos hf.1.1 hf.1.2 x y) hh
  rw [log_mul (edges_pos hf.1.1 hf.1.2 c y).ne' (by positivity),log_rpow (by positivity)] at hs
  rw [fee] at hy
  rw [fee,extent]
  linarith

theorem complete_value_le (hf : Both f) (hi : Function.Injective (pair x y)) (h : Complete x y) :
    f (edges x y) ≤ (Fintype.card E:ℝ)^(2/3:ℝ) := by
  have hx := volume_pos x
  have hy := volume_pos y
  have hh := capacity hf x y
  rw [fee,extent,extent,← log_mul (by positivity) (by positivity),← Nat.cast_mul,complete_volume hi h] at hh
  have he := Fintype.card_pos (α:=E)
  rw [← log_le_log_iff (edges_pos hf.1.1 hf.1.2 x y) (by positivity),log_rpow (by positivity)]
  linarith

end ATG.Graphs
