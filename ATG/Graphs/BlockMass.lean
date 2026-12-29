module

public import ATG.Graphs.Capacity

/-! On a union of complete components, a positive unnormalised mass
with constant local product also pays for all the components. -/

@[expose] public section
noncomputable section
namespace ATG.Graphs
open ATG.A ATG.Types ATG.B Finset Real
open scoped Classical

variable {E I J : Type} [Fintype E] {x : E → I} {y : E → J}

theorem degree_product (hi : Function.Injective (pair x y)) (h : Bicliques x y) (e : E) :
    tally x (x e) * tally y (y e) = tally (component x y) (component x y e) := by
  let A := {d // x d = x e}
  let B := {d // y d = y e}
  let C := {d // component x y d = component x y e}
  have ha (a : A) : component x y a.val = component x y e := same_component (Or.inl a.property)
  have hb (b : B) : component x y b.val = component x y e := same_component (Or.inr b.property)
  have hx (p : A × B) : ∃ d : C, x d.val = x p.2.val ∧ y d.val = y p.1.val := by
    obtain ⟨d,hd,he⟩ := h _ _ ((hb p.2).trans (ha p.1).symm)
    exact ⟨⟨d,(same_component (y:=y) (Or.inl hd)).trans (hb p.2)⟩,hd,he⟩
  choose g hg using hx
  have hbij : Function.Bijective g := by
    constructor
    · intro p q he
      apply Prod.ext
      · apply Subtype.ext
        exact hi (Prod.ext (p.1.property.trans q.1.property.symm)
          ((hg p).2.symm.trans (by rw [he,(hg q).2];rfl)))
      apply Subtype.ext
      exact hi (Prod.ext ((hg p).1.symm.trans (by rw [he,(hg q).1];rfl))
        (p.2.property.trans q.2.property.symm))
    intro d
    obtain ⟨a,ha,ha'⟩ := h _ _ d.property.symm
    obtain ⟨b,hb',hb⟩ := h _ _ d.property
    let p : A × B := (⟨a,ha⟩,⟨b,hb⟩)
    exact ⟨p,Subtype.ext (hi (Prod.ext ((hg p).1.trans hb') ((hg p).2.trans ha')))⟩
  have hcard := Fintype.card_of_bijective hbij
  rw [Fintype.card_prod] at hcard
  unfold tally
  convert hcard using 3

def blockMass (x : E → I) (y : E → J) (e : E) : ℝ :=
  (tally (component x y) (component x y e):ℝ)^(-(1/3:ℝ))

theorem blockMass_pos (x : E → I) (y : E → J) (e : E) : 0 < blockMass x y e := by
  have h := tally_at (component x y) e
  unfold blockMass
  positivity

theorem count_marginal (l : E → I) (w : E → ℝ) (e : E)
    (h : ∀ d, l d = l e → w d = w e) : marginal l w (l e) = tally l (l e) * w e := by
  rw [marginal,←sum_filter,sum_congr (g := fun _ => w e) rfl
    (fun d hd => h d (mem_filter.mp hd).2),sum_const,nsmul_eq_mul,tally,Fintype.card_subtype]


theorem block_weight (hi : Function.Injective (pair x y)) (h : Bicliques x y) (e : E) :
    weight x y (blockMass x y) e = 1 := by
  have hx : ∀ d, x d = x e → blockMass x y d = blockMass x y e := by
    intro d hd
    rw [blockMass,blockMass,same_component (y:=y) (Or.inl hd)]
  have hy : ∀ d, y d = y e → blockMass x y d = blockMass x y e := by
    intro d hd
    rw [blockMass,blockMass,same_component (x:=x) (Or.inr hd)]
  rw [weight,count_marginal _ _ _ hx,count_marginal _ _ _ hy]
  let n := tally (component x y) (component x y e)
  have hn : (0:ℝ) < n := by exact_mod_cast tally_at (component x y) e
  calc
    _ = (tally x (x e):ℝ) * tally y (y e) * (blockMass x y e)^3 := by ring
    _ = (n:ℝ) * ((n:ℝ)^(-(1/3:ℝ)))^3 := by rw [← Nat.cast_mul,degree_product hi h]; rfl
    _ = 1 := by
      rw [← rpow_mul_natCast hn.le,show (-(1/3:ℝ)) * (↑(3:ℕ)) = -1 by norm_num,rpow_neg_one]
      exact mul_inv_cancel₀ hn.ne'

theorem tally_card {K : Type} [DecidableEq K] (t : E → K) (k : K) :
    tally t k = Fintype.card {d // t d = k} := by
  unfold tally
  congr!

variable [Fintype I] [Fintype J] {f : Evaluation}

theorem block_sum (hf : Both f) (hi : Function.Injective (pair x y)) (h : Bicliques x y)
    (c : Component x y) :
    f (partTensor x y (component x y) c) ≤
      ∑ e : {e // component x y e = c}, blockMass x y e.val := by
  let A := {e // component x y e = c}
  have : Nonempty A := component_inhabited _
  let u := fun a : A => x a.val
  let v := fun a : A => y a.val
  have hu : Function.Injective (pair u v) := fun a b h => Subtype.ext (hi h)
  have hp : (0:ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  have he (e : A) : blockMass x y e.val = (Fintype.card A:ℝ)^(-(1/3:ℝ)) := by
    rw [blockMass,e.property,tally_card]
  apply (part_bound hf.1.1.1 x y (component x y) c u v (fun e he => ⟨⟨e,he⟩,rfl,rfl⟩)).trans
  apply (complete_value_le hf hu (component_complete h c)).trans
  rw [sum_congr rfl (fun e _ => he e),sum_const,card_univ,nsmul_eq_mul]
  rw [show (2/3:ℝ) = 1 + -(1/3:ℝ) by norm_num, rpow_add hp,rpow_one]

theorem block_bound (hf : Both f) (hi : Function.Injective (pair x y)) (h : Bicliques x y) :
    f (edges x y) ≤ ∑ e, blockMass x y e := by
  let : Fintype (Component x y) := Fintype.ofFinite _
  have he : edges x y = ∑ c, partTensor x y (component x y) c := by
    funext i e j
    simp only [Finset.sum_apply,partTensor]
    rw [sum_eq_single (component x y e)]
    · simp
    · intro c _ hc
      exact ite_eq_right hc.symm
    simp
  rw [he,← Fintype.sum_fiberwise (component x y)]
  apply (weighted_sum (by norm_num : (1:ℝ)/3 < 1) (original_weight.mpr hf.1) _ _).trans
  exact sum_le_sum (fun c _ => block_sum hf hi h c)

end ATG.Graphs
