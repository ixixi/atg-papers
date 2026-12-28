module

public import ATG.E.Eight
public import ATG.E.Gain

/-! Checking the compressed tables against the expanded line schedules.
A star is printed as the digit 6 in a four-digit pattern. Rotate to put
the variable digit first. Only the remaining three positions have to
be matched, as all schedules also include the cyclic rotations. -/

@[expose] public section

namespace ATG.Projective
open Matrix

abbrev Pattern := ℕ × Op × ℕ

/-- Read the three digits cyclically after the star. -/
def fixedCode (x : ℕ) : ℕ × ℕ × ℕ :=
  let a := x / 1000
  let b := x / 100 % 10
  let c := x / 10 % 10
  let d := x % 10
  if a = 6 then (b,c,d) else if b = 6 then (c,d,a)
    else if c = 6 then (d,a,b) else (a,b,c)

def sortThree (a b c : ℕ) : ℕ × ℕ × ℕ :=
  let u := min a (min b c)
  let v := max a (max b c)
  (u,a+b+c-u-v,v)

def swapCode (joint localFlip : Bool) (a : ℕ) : ℕ :=
  if (if a < 2 then localFlip else joint) then
    (if a % 2 = 0 then a+1 else a-1)
  else a

/-- Encode as a 2 or 3 followed by the sorted input and output lists. -/
def moveCode (joint localFlip : Bool) (o : Op) : ℕ :=
  let f := swapCode joint localFlip
  match o with
  | .drop a => 10 + f a
  | .pair a b t => 2000 + 100 * min (f a) (f b) + 10 * max (f a) (f b) + f t
  | .triple a b c t u =>
    let (i,j,k) := sortThree (f a) (f b) (f c)
    300000 + 10000*i + 1000*j + 100*k + 10*min (f t) (f u) + max (f t) (f u)

def lineCode (full joint : Bool) (t : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  let f := fun x => if x < 2 then 0 else swapCode joint false x
  let (a,b,c) := (f t.1,f t.2.1,f t.2.2)
  if full then sortThree a b c else (a,b,c)

/-- A fixed position outside {0,1} can absorb a parity correction for free.
Otherwise the parity of the fixed swaps determines the moving swap. -/
def rowCodes (full : Bool) (t : Triple) (p : Pattern) : List ℕ :=
  let (w,o,r) := p
  let u := fixedCode w
  let v := (t.1.val,t.2.1.val,t.2.2.val)
  let f := fun joint =>
    if lineCode full joint u = lineCode full false v then
      let g := fun flip => 1000000 * r + moveCode joint flip o
      if full || u.1 ≥ 2 || u.2.1 ≥ 2 || u.2.2 ≥ 2 then [g false,g true]
      else [g ((u.1 + u.2.1 + u.2.2 + v.1 + v.2.1 + v.2.2) % 2 == 1)]
    else []
  (f false ++ f true).eraseDups

def insertCode (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertCode x ys

def sortedCodes (l : List ℕ) := l.foldr insertCode []

def checkPatterns (full : Bool) (patterns : List Pattern) (l : Batch) : Prop :=
  ∀ a b c : Letter,
    let t := (a,b,c)
    sortedCodes (patterns.flatMap (rowCodes full t)) =
      sortedCodes ((l t).map fun m => 1000000 * m.1 + moveCode false false m.2)

instance patternsDec (full : Bool) (patterns : List Pattern) (l : Batch) :
    Decidable (checkPatterns full patterns l) := by
  unfold checkPatterns
  infer_instance

def eightPatterns1 : List Pattern :=
  [(0006, .triple 0 4 5 2 3, 2),
   (0046, .pair 0 4 3, 2),
   (0046, .pair 2 4 3, 1),
   (0262, .triple 0 1 4 3 5, 3),
   (0226, .pair 2 4 3, 4),
   (0624, .triple 0 2 4 3 5, 1),
   (0264, .triple 0 1 4 2 3, 1),
   (0246, .triple 0 1 4 2 3, 1),
   (0246, .triple 0 1 4 3 5, 4),
   (0642, .pair 2 4 3, 1),
   (0462, .pair 2 4 3, 2),
   (0644, .pair 2 4 3, 2),
   (0464, .pair 2 4 3, 2),
   (0464, .pair 2 4 5, 2),
   (0446, .triple 0 2 4 3 5, 1),
   (2264, .triple 0 1 4 3 5, 1),
   (2246, .pair 0 4 3, 1),
   (2464, .triple 0 1 4 2 3, 1),
   (4446, .pair 2 4 3, 2)]

set_option maxHeartbeats 16000000 in
theorem eightCompression1 : checkPatterns false eightPatterns1 eightBatch1 := by
  decide +kernel

/-- The first row at two successive choices of the fixed triple. -/
theorem eight_first_row :
    rowCodes false (0,0,0) (0006, .triple 0 4 5 2 3, 2) =
      [2000000 + moveCode false false (.triple 0 4 5 2 3)] ∧
    rowCodes false (1,0,0) (0006, .triple 0 4 5 2 3, 2) =
      [2000000 + moveCode false false (.triple 1 4 5 2 3)] := by
  decide +kernel

def eightPatterns2 : List Pattern :=
  [(0265, .triple 3 4 5 0 2, 1),
   (0436, .triple 2 4 5 0 3, 1),
   (0645, .triple 2 4 5 0 1, 2),
   (2264, .triple 0 1 4 3 5, 1),
   (2426, .triple 0 2 4 3 5, 1),
   (2464, .pair 2 4 3, 2),
   (2446, .pair 2 4 0, 1),
   (2446, .pair 2 4 3, 1),
   (2655, .triple 0 1 5 2 3, 1),
   (2565, .pair 3 5 2, 1),
   (0006, .triple 1 4 5 2 3, 2),
   (0062, .triple 0 4 5 2 3, 1),
   (0062, .triple 2 4 5 0 3, 1)]

set_option maxHeartbeats 16000000 in
theorem eightCompression2 : checkPatterns false eightPatterns2 eightBatch2 := by
  decide +kernel

def eightPatterns3 : List Pattern :=
  [(2264, .pair 4 5 3, 1),
   (2256, .pair 4 5 3, 1),
   (2365, .pair 3 5 2, 1),
   (2356, .pair 3 5 2, 1),
   (2426, .pair 4 5 3, 1),
   (2436, .triple 0 1 4 2 3, 1),
   (2526, .pair 4 5 3, 1),
   (2536, .pair 3 5 2, 1),
   (0046, .triple 0 4 5 2 3, 1),
   (0206, .pair 4 5 3, 1),
   (0622, .triple 0 4 5 2 3, 1),
   (0262, .triple 0 4 5 2 3, 1),
   (0624, .triple 0 1 4 2 3, 1),
   (0246, .triple 0 1 4 2 3, 1),
   (0406, .pair 0 4 3, 1),
   (0406, .pair 2 4 3, 2),
   (0642, .triple 0 1 4 2 3, 1),
   (0642, .pair 2 4 3, 2),
   (0643, .pair 2 4 3, 1),
   (2226, .pair 0 4 3, 3)]

set_option maxHeartbeats 16000000 in
theorem eightCompression3 : checkPatterns false eightPatterns3 eightBatch3 := by
  decide +kernel

def eightPatterns4 : List Pattern :=
  [(0062, .triple 0 4 5 2 3, 2),
   (0206, .triple 0 4 5 2 3, 2),
   (0622, .triple 0 1 4 2 3, 2),
   (0262, .pair 4 5 3, 2),
   (0226, .triple 0 4 5 2 3, 1),
   (0226, .pair 2 4 3, 1),
   (0263, .triple 0 4 5 2 3, 1),
   (0263, .pair 4 5 3, 2),
   (0236, .pair 4 5 3, 1),
   (2263, .triple 0 4 5 2 3, 1),
   (2236, .triple 0 4 5 2 3, 1),
   (2326, .triple 2 4 5 0 3, 1)]

set_option maxHeartbeats 16000000 in
theorem eightCompression4 : checkPatterns false eightPatterns4 eightBatch4 := by
  decide +kernel

def gainPatterns1 : List Pattern :=
  [(0046, .triple 0 1 4 2 3, 1326),
   (0226, .triple 0 2 4 3 5, 1147),
   (0246, .triple 0 2 4 3 5, 2513),
   (0446, .triple 0 2 4 3 5, 863),
   (2246, .triple 0 2 4 3 5, 3474),
   (2446, .triple 0 2 4 3 5, 4290),
   (4446, .pair 2 4 5, 3336),
   (4446, .triple 0 2 4 3 5, 2622)]

set_option maxHeartbeats 16000000 in
theorem gainCompression1 : checkPatterns true gainPatterns1 gainBatch1 := by
  decide +kernel

def gainPatterns2 : List Pattern :=
  [(2446, .triple 0 1 2 3 5, 72),
   (2556, .triple 0 3 5 2 4, 874),
   (4456, .pair 0 2 3, 296),
   (4456, .triple 0 2 4 1 3, 1430),
   (0006, .triple 0 4 5 2 3, 8508),
   (0026, .pair 4 5 3, 1326),
   (0226, .triple 0 1 4 2 3, 15854),
   (0446, .triple 0 2 4 3 5, 3032),
   (2346, .triple 0 1 4 2 3, 852)]

set_option maxHeartbeats 16000000 in
theorem gainCompression2 : checkPatterns true gainPatterns2 gainBatch2 := by
  decide +kernel

def gainPatterns3 : List Pattern :=
  [(0046, .triple 0 2 4 1 3, 4442),
   (0246, .triple 0 1 4 2 3, 2010),
   (0246, .triple 0 4 5 2 3, 1330),
   (0446, .pair 2 4 3, 2),
   (0446, .triple 2 4 5 0 3, 1387),
   (0456, .pair 4 5 2, 1180),
   (2256, .pair 4 5 3, 1748),
   (2456, .triple 2 4 5 0 3, 1300)]

set_option maxHeartbeats 16000000 in
theorem gainCompression3 : checkPatterns true gainPatterns3 gainBatch3 := by
  decide +kernel

def gainPatterns4 : List Pattern :=
  [(0046, .triple 0 1 4 2 3, 4442),
   (0256, .triple 3 4 5 0 2, 2423),
   (2226, .pair 0 4 3, 4362),
   (2246, .triple 0 2 4 1 3, 780),
   (2346, .triple 0 4 5 2 3, 455),
   (2346, .triple 2 4 5 0 3, 845),
   (0026, .triple 0 4 5 2 3, 4442)]

set_option maxHeartbeats 16000000 in
theorem gainCompression4 : checkPatterns true gainPatterns4 gainBatch4 := by
  decide +kernel

def gainPatterns5 : List Pattern :=
  [(0026, .triple 0 4 5 2 3, 2889),
   (0026, .triple 2 4 5 0 3, 1755),
   (0226, .triple 2 4 5 0 3, 5993),
   (0236, .triple 0 4 5 2 3, 2194),
   (2226, .triple 0 1 4 2 3, 72),
   (2236, .triple 0 4 5 2 3, 4314),
   (2236, .triple 2 4 5 0 3, 12)]

set_option maxHeartbeats 16000000 in
theorem gainCompression5 : checkPatterns true gainPatterns5 gainBatch5 := by
  decide +kernel

end ATG.Projective
