module

public import ATG.A.Plane

/-! The graph arguments use one Walsh inequality and local rules at three
orderings of the same sites. The edge index is last in the Walsh argument
and in the middle for the two copying arguments. -/

@[expose] public section
noncomputable section
namespace ATG.Graphs

open ATG.A

def reverseSites (f : Evaluation) : Evaluation :=
  fun {_ _ _} [_] [_] [_] T => f (fun i j k => T k j i)

def Both (f : Evaluation) : Prop :=
  (LocalRules f ∧ Multiplicative f) ∧
  LocalRules (reverseSites f) ∧ Multiplicative (reverseSites f)

def middle (f : Evaluation) : Evaluation :=
  fun {_ _ _} [_] [_] [_] T => f (fun i j e => T i e j)

def WalshRules (f : Evaluation) : Prop :=
  LocalRules f ∧ Multiplicative f ∧
    3/2 * (64:ℝ) + 1 + excess 64 ≤ bits (f (listTensor (twoBases ℂ 64)))

def System (f : Evaluation) : Prop := WalshRules f ∧ Both (middle f)

variable {f : Evaluation}

theorem walshRules_of_planar (hf : Planar f) : WalshRules f :=
  ⟨hf.1, hf.2.1, planar_excess hf (show 0 < 64 by norm_num)⟩

theorem system_of_planar (hf : Planar f) (hb : Both (middle f)) : System f :=
  ⟨walshRules_of_planar hf, hb⟩

end ATG.Graphs
