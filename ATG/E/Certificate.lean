module

public import ATG.E.Steps

/-! A finite certificate shared by all configurations of six distinct directions.
Each table cell lists the four multiplicities in first-digit order. -/

@[expose] public section

namespace ATG.Projective
open Matrix

def firstSet (i : Letter) : Bool := i == 0 || i == 1 || i == 2 || i == 4
def secondSet (i : Letter) : Bool := i == 0 || i == 1 || i == 3 || i == 5
def outputSet (i : Letter) : Bool := i < 4

def cube (S : Letter → Bool) (w : Triple) : ℕ :=
  if S w.1 && S w.2.1 && S w.2.2 then 1 else 0

def start : Triple → ℕ := cube firstSet + cube secondSet
def finish : Triple → ℕ := cube outputSet

def cell (T : Letter → Letter → ℕ) (w : Triple) : ℕ :=
  if w.1 < 4 then (T w.2.1 w.2.2 / 10^(3-w.1.val)) % 10 else 0

def firstTable : Triple → ℕ := cell
  ![![2221, 2221, 1110, 1101, 0021, 1101],
    ![2221, 2221, 1110, 1101, 0021, 1101],
    ![0021, 0021, 1101, 0000, 1110, 0000],
    ![0012, 0012, 0000, 1110, 0000, 1101],
    ![1101, 1101, 1101, 0000, 1101, 0000],
    ![1101, 1101, 0000, 1101, 0000, 1101]]

def secondTable : Triple → ℕ := cell
  ![![2221, 2221, 0000, 0001, 0011, 1101],
    ![2221, 2221, 0000, 0001, 0011, 1101],
    ![0022, 0022, 2200, 1100, 1110, 1101],
    ![1112, 1112, 1111, 2210, 0010, 0000],
    ![0000, 0000, 0000, 0000, 0000, 0000],
    ![0000, 0000, 0000, 0000, 0000, 0000]]

def oneSteps : List Step :=
  [⟨0,0,0,.pair 4 5 2⟩, ⟨0,0,1,.pair 4 5 2⟩, ⟨0,0,2,.drop 4⟩,
   ⟨0,0,3,.drop 5⟩, ⟨0,0,4,.triple 0 1 4 2 3⟩, ⟨0,0,5,.drop 5⟩,
   ⟨0,1,0,.pair 4 5 2⟩, ⟨0,1,1,.pair 4 5 2⟩, ⟨0,1,2,.drop 4⟩,
   ⟨0,1,3,.drop 5⟩, ⟨0,1,4,.triple 0 1 4 2 3⟩, ⟨0,1,5,.drop 5⟩,
   ⟨0,2,0,.triple 0 1 4 2 3⟩, ⟨0,2,1,.triple 0 1 4 2 3⟩, ⟨0,2,2,.pair 2 4 3⟩,
   ⟨0,2,4,.drop 4⟩, ⟨0,3,0,.triple 0 1 5 2 3⟩, ⟨0,3,1,.triple 0 1 5 2 3⟩,
   ⟨0,3,3,.pair 3 5 2⟩, ⟨0,3,5,.drop 5⟩, ⟨0,4,0,.pair 2 4 3⟩,
   ⟨0,4,1,.pair 2 4 3⟩, ⟨0,4,2,.pair 2 4 3⟩, ⟨0,4,4,.pair 2 4 3⟩,
   ⟨0,5,0,.drop 5⟩, ⟨0,5,1,.drop 5⟩, ⟨0,5,3,.drop 5⟩,
   ⟨0,5,5,.drop 5⟩]

def twoSteps : List Step :=
  [⟨1,0,0,.pair 4 5 3⟩, ⟨1,0,1,.pair 4 5 3⟩, ⟨1,0,2,.triple 0 1 4 2 3⟩,
   ⟨1,0,3,.triple 0 1 5 2 3⟩, ⟨1,0,4,.drop 4⟩, ⟨1,0,5,.pair 3 5 2⟩,
   ⟨1,1,0,.pair 4 5 3⟩, ⟨1,1,1,.pair 4 5 3⟩, ⟨1,1,2,.triple 0 1 4 2 3⟩,
   ⟨1,1,3,.triple 0 1 5 2 3⟩, ⟨1,1,4,.drop 4⟩, ⟨1,1,5,.pair 3 5 2⟩,
   ⟨1,2,2,.pair 0 1 3⟩, ⟨1,2,4,.pair 0 1 3⟩, ⟨1,3,0,.pair 4 5 2⟩,
   ⟨1,3,1,.pair 4 5 2⟩, ⟨1,3,2,.pair 2 4 3⟩, ⟨1,3,3,.drop 5⟩,
   ⟨1,3,4,.drop 4⟩, ⟨1,3,5,.pair 3 5 2⟩]

def threeSteps : List Step :=
  [⟨2,0,0,.triple 0 1 5 2 3⟩, ⟨2,0,1,.triple 0 1 5 2 3⟩, ⟨2,0,2,.triple 2 4 5 0 1⟩,
   ⟨2,0,3,.drop 3⟩, ⟨2,1,0,.triple 0 1 5 2 3⟩, ⟨2,1,1,.triple 0 1 5 2 3⟩,
   ⟨2,1,2,.triple 2 4 5 0 1⟩, ⟨2,1,3,.drop 3⟩, ⟨2,2,0,.triple 0 1 4 2 3⟩,
   ⟨2,2,1,.triple 0 1 4 2 3⟩, ⟨2,2,2,.triple 0 1 4 2 3⟩, ⟨2,2,3,.drop 4⟩,
   ⟨2,3,0,.pair 4 5 2⟩, ⟨2,3,1,.pair 4 5 2⟩, ⟨2,3,2,.triple 0 1 5 2 3⟩,
   ⟨2,3,3,.pair 0 1 3⟩]

set_option maxHeartbeats 4000000 in
theorem one_ok : stageOK oneSteps start firstTable := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem two_ok : stageOK twoSteps firstTable secondTable := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem three_ok : stageOK threeSteps secondTable finish := by
  decide +kernel

theorem three_stages {K : Type*} [Field K] {d : Letter → Plane K} (hd : Six d) :
    Realizes K (direction d) start finish :=
  ((stage_realizes hd one_ok).compose (stage_realizes hd two_ok)).compose
    (stage_realizes hd three_ok)
def volume (P : Triple → ℕ) : ℕ := ∑ a : Letter, ∑ b : Letter, ∑ c : Letter, P (a,b,c)

set_option maxHeartbeats 1600000 in
theorem volume_table :
    volume start = 128 ∧ volume firstTable = 100 ∧ volume secondTable = 80 ∧
    volume finish = 64 := by
  decide +kernel

theorem stage_axes :
    oneSteps.all (fun s => s.j == 0) ∧ twoSteps.all (fun s => s.j == 1) ∧
    threeSteps.all (fun s => s.j == 2) := by decide +kernel

theorem stage_counts : oneSteps.length = 28 ∧ twoSteps.length = 20 ∧ threeSteps.length = 16 ∧
    128 - 28 = 100 ∧ 100 - 20 = 80 ∧ 80 - 16 = 64 := by decide +kernel

/-- No change is hidden by using and making the same letter in a stage. -/
def readable (l : List Step) : Bool :=
  (l.map (fun s => (s.b,s.c))).eraseDups.length == l.length &&
  l.all fun s => match s.op with
    | .drop _ => true
    | .pair a b t => a != t && b != t
    | .triple a b c t u => a != t && b != t && c != t && a != u && b != u && c != u

theorem stage_readable : readable oneSteps ∧ readable twoSteps ∧ readable threeSteps := by
  decide +kernel

end ATG.Projective
