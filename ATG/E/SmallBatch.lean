module

public import ATG.E.Depth

/-! Four independent tables, one per axis, for schedules with small multiplicities. -/

@[expose] public section

namespace ATG.Projective
open Finset

abbrev FourTables := Fin 4 → Batch

def perAxis (f : Op → Letter → ℕ) (r : FourTables) : Quad → ℕ :=
  batchCount f 0 (r 0) + batchCount f 1 (r 1) + batchCount f 2 (r 2) + batchCount f 3 (r 3)

def rowLoss (l : Row) := (l.map Prod.fst).sum

def lineTotal (f : Fin 4 → Triple → ℕ) :=
  ∑ j : Fin 4, ∑ a : Letter, ∑ b : Letter, ∑ c : Letter, f j (a,b,c)

def checksBatch (r : FourTables) (s t : Quad → ℕ) (n : ℕ) : Prop :=
  (∀ j, Valid (r j)) ∧ Covers4 (perAxis Op.takeAt r) (perAxis Op.putAt r) s t ∧
    lineTotal (fun j v => rowLoss (r j v)) = n

instance checksBatchDec (r : FourTables) (s t : Quad → ℕ) (n : ℕ) :
    Decidable (checksBatch r s t n) := by unfold checksBatch; infer_instance

theorem perAxis_layer {K : Type*} [Field K] {D : Letter → Plane K} (hd : Six D)
    {r : FourTables} {s t : Quad → ℕ} {n : ℕ} (h : checksBatch r s t n) : Layer D s t :=
  ((((batch_layer hd 0 (h.1 0)).parallel (batch_layer hd 1 (h.1 1))).parallel
    (batch_layer hd 2 (h.1 2))).parallel (batch_layer hd 3 (h.1 3))).cover h.2.1

/-- Two printed columns, with the first three positions cycled in the first column. -/
def readLoss (f g : Letter → ℕ) (j : Fin 4) (v : Triple) : ℕ :=
  let digit (n : ℕ) (b c : Letter) := n / 10^(35 - (6*b.val+c.val)) % 10
  let (a,b,c) := v
  if j = 0 then digit (f a) b c else if j = 1 then digit (f a) c b
  else if j = 2 then digit (f b) c a else digit (g a) b c

def checksLoss (L : Fin 4 → Triple → ℕ) (rs : List FourTables)
    (n m v : ℕ) : Prop :=
  (∀ j a b c, L j (a,b,c) = (rs.map (fun r => rowLoss (r j (a,b,c)))).sum) ∧
  lineTotal (fun j t => if L j t = 0 then 0 else 1) = n ∧
  lineTotal L = m ∧ 7*m = v

instance checksLossDec (L : Fin 4 → Triple → ℕ) (rs : List FourTables) (n m v : ℕ) :
    Decidable (checksLoss L rs n m v) := by unfold checksLoss; infer_instance

end ATG.Projective
