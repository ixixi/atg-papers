module

public import ATG.E.StaticBalance
public import ATG.E.Depth

/-! The four-dimensional grid uses the same family of operations and depth. -/

@[expose] public section

namespace ATG.Projective
open Finset
noncomputable section

variable {K : Type*} [Field K] {D : Letter → Plane K}

def gridPlace (p : Fin 4 × Triple) := place4 p.1 p.2
def gridLines (D : Letter → Plane K) (_ : Fin 4 × Triple) := D

theorem grid_distinct (hd : Six D) : Directions (gridLines D) :=
  ⟨fun _ => six_nonzero hd,fun _ => hd⟩

theorem grid_scatter (j : Fin 4) (t : Triple) (s : Stock Letter) :
    scatter (gridPlace (j,t)) s = extend4 j t s := by
  funext w
  have he (a : Letter) : place4 j t a = w ↔ (a,t) = rotate4 j w := by
    constructor
    · rintro rfl
      unfold place4
      fin_cases j <;> rfl
    · intro ha
      rw [place4, ha, rotate4_back]
  simp only [scatter,gridPlace,extend4,he]
  obtain ⟨a,b⟩ := rotate4 j w
  by_cases ht : t = b <;> simp [ht]

variable {s t u : Stock Quad} {n : ℕ}

theorem Layer.simultaneous (h : Layer D s t) : Simultaneous gridPlace (gridLines D) s t := by
  induction h with
  | line j p a => rw [← grid_scatter,← grid_scatter]; exact .line (j,p) a
  | thin a => exact .thin a
  | parallel _ _ a b => exact .sum a b

theorem Depth.execution (h : Depth D n s t) : Exec (Simultaneous gridPlace (gridLines D)) n s t := by
  induction h with
  | zero a => exact .zero a
  | step a _ b => exact b.prepend (parallel_lines _ _) a.simultaneous

theorem grid_layer (h : Simultaneous gridPlace (gridLines D) s t) :
    ∃ t', t ≤ t' ∧ Layer D s t' := by
  induction h with
  | line i a =>
    obtain ⟨j,p⟩ := i
    rw [grid_scatter,grid_scatter]
    exact ⟨_,le_rfl,.line j p a⟩
  | thin a => exact ⟨_,le_rfl,.thin a⟩
  | sum _ _ h k =>
    obtain ⟨_,hu,ha⟩ := h
    obtain ⟨_,hv,hb⟩ := k
    exact ⟨_,add_le_add hu hv,ha.parallel hb⟩
  | trim _ h ih =>
    obtain ⟨_,hu,ha⟩ := ih
    exact ⟨_,h.trans hu,ha⟩

theorem Depth.append_layer (h : Depth D n s t) (a : Layer D t u) : Depth D (n+1) s u := by
  induction h with
  | @zero s t ht =>
    have he : t + (s-t) = s := funext fun x => Nat.add_sub_of_le (ht x)
    have hh := a.parallel (Layer.thin (s := s-t) (t := 0) (fun _ => Nat.zero_le _))
    rw [he,add_zero] at hh
    exact .step hh (.zero le_rfl)
  | step h _ ih => exact .step h (ih a)

theorem grid_iff : Exec (Simultaneous gridPlace (gridLines D)) n s t ↔ Depth D n s t := by
  refine ⟨fun h => ?_,Depth.execution⟩
  induction h with
  | zero a => exact .zero a
  | step _ a ih =>
    obtain ⟨_,hu,ha⟩ := grid_layer a
    exact (ih.append_layer ha).discard hu

end
end ATG.Projective
