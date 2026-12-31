module

public import ATG.A.CVZ.States

/-! Variational quantum values and their behavior on sums and products. -/

@[expose] public section
noncomputable section
namespace ATG.A.CVZ
open Finset Real
open scoped Classical ComplexConjugate

variable {I J K L M N A B C : Type}
  [Fintype I] [Fintype J] [Fintype K] [Fintype L] [Fintype M] [Fintype N]
  [Fintype A] [Fintype B] [Fintype C]
  {X : Triple I J K} {Y : Triple L M N} {x y b v w : ℝ}

def score (x y b : ℝ) (p : I → ℝ) (q : J → ℝ) (r : K → ℝ) : ℝ :=
  x * entropyNat p + y * entropyNat q + b * entropyNat r

def samples (x y b : ℝ) (X : Triple I J K) : Set ℝ :=
  {v | v = 0 ∨ ∃ (A B C : Type) (_ : Fintype A) (_ : Fintype B) (_ : Fintype C)
      (T : Triple A B C) (p : A → ℝ) (q : B → ℝ) (r : C → ℝ),
      reach X T ∧ State T p q r ∧ v = exp (score x y b p q r)}

def quantum (x y b : ℝ) : Evaluation := fun X => sSup (samples x y b X)

theorem sample {T : Triple A B C} {p : A → ℝ} {q : B → ℝ} {r : C → ℝ}
    (h : reach X T) (hs : State T p q r) :
    exp (score x y b p q r) ∈ samples x y b X :=
  Or.inr ⟨A,B,C,‹_›,‹_›,‹_›,T,p,q,r,h,hs,rfl⟩

theorem sample_zero (x y b : ℝ) (X : Triple I J K) : 0 ∈ samples x y b X := Or.inl rfl

theorem sample_nonneg (h : v ∈ samples x y b X) : 0 ≤ v := by
  rcases h with rfl|⟨_,_,_,_,_,_,_,_,_,_,_,_,rfl⟩
  · exact le_rfl
  exact (exp_pos _).le

theorem sample_le (h : reach X Y) : samples x y b Y ⊆ samples x y b X := by
  rintro v (rfl|⟨A,B,C,i,j,k,T,p,q,r,h',hs,rfl⟩)
  · exact sample_zero _ _ _ _
  exact sample (h.trans h') hs

theorem samples_zero (x y b : ℝ) :
    samples x y b (0 : Triple I J K) = {0} := by
  ext v
  constructor
  · rintro (rfl|⟨A,B,C,i,j,k,T,p,q,r,⟨a,d,c,rfl⟩,h,rfl⟩)
    · rfl
    exact (h.nonzero (by funext i j k; simp [localImage])).elim
  · rintro (rfl : v = 0)
    exact sample_zero _ _ _ _

theorem quantum_zero (x y b : ℝ) : quantum x y b (0 : Triple I J K) = 0 := by
  rw [quantum, samples_zero, csSup_singleton]

theorem sample_mul (h : v ∈ samples x y b X) (h' : w ∈ samples x y b Y) :
    v*w ∈ samples x y b (grouped X Y) := by
  rcases h with rfl|⟨A,B,C,i,j,k,T,p,q,r,h,hs,rfl⟩
  · rw [zero_mul]; exact sample_zero _ _ _ _
  rcases h' with rfl|⟨D,E,F,l,m,n,U,s,t,u,h',hs',rfl⟩
  · rw [mul_zero]; exact sample_zero _ _ _ _
  have he : score x y b p q r + score x y b s t u =
      score x y b (independent p s) (independent q t) (independent r u) := by
    rw [score,score,score,entropy_independent hs.first hs'.first,
      entropy_independent hs.second hs'.second, entropy_independent hs.third hs'.third]
    ring
  rw [← exp_add, he]
  exact sample (h.product h') (hs.product hs')

theorem sample_inl (h : v ∈ samples x y b X) (Y : Triple L M N) :
    v ∈ samples x y b (blockSum X Y) := by
  apply sample_le _ h
  refine ⟨fun i => delta (.inl i),fun j => delta (.inl j),fun k => delta (.inl k),?_⟩
  funext i j k
  simp [localImage, delta, ite_mul, blockSum]

theorem sample_inr (X : Triple I J K) (h : v ∈ samples x y b Y) :
    v ∈ samples x y b (blockSum X Y) := by
  apply sample_le _ h
  refine ⟨fun i => delta (.inr i),fun j => delta (.inr j),fun k => delta (.inr k),?_⟩
  funext i j k
  simp [localImage, delta, ite_mul, blockSum]

theorem sample_add (hw : x+y+b=1) (h : v ∈ samples x y b X) (h' : w ∈ samples x y b Y) :
    v+w ∈ samples x y b (blockSum X Y) := by
  rcases h with rfl|⟨A,B,C,i,j,k,T,p,q,r,h,hs,rfl⟩
  · rw [zero_add]; exact sample_inr X h'
  rcases h' with rfl|⟨D,E,F,l,m,n,U,s,t,u,h',hs',rfl⟩
  · rw [add_zero]; exact sample_inl (sample h hs) Y
  let S := exp (score x y b p q r) + exp (score x y b s t u)
  have hS : 0 < S := by unfold S; positivity
  let a := exp (score x y b p q r) / S
  let d := exp (score x y b s t u) / S
  have had : a + d = 1 := by unfold a d; rw [← add_div]; exact div_self hS.ne'
  have ha : 0 < a := div_pos (exp_pos _) hS
  have hd : 0 < d := div_pos (exp_pos _) hS
  have la : log a = score x y b p q r - log S := by
    rw [show a = _ from rfl, log_div (exp_pos _).ne' hS.ne',log_exp]
  have ld : log d = score x y b s t u - log S := by
    rw [show d = _ from rfl, log_div (exp_pos _).ne' hS.ne',log_exp]
  have he : score x y b (mixture a d p s) (mixture a d q t) (mixture a d r u) = log S := by
    rw [score, entropy_mixture a d hs.first hs'.first, entropy_mixture a d hs.second hs'.second,
      entropy_mixture a d hs.third hs'.third]
    calc
      _ = a * (score x y b p q r - (x+y+b)*log a) +
          d * (score x y b s t u - (x+y+b)*log d) := by unfold score; ring
      _ = (a+d)*log S := by rw [la,ld,hw]; ring
      _ = _ := by rw [had,one_mul]
  have ht : reach (blockSum X Y) (blend a d T U) :=
    (h.scale _).direct (h'.scale _)
  have hr := sample (x := x) (y := y) (b := b) ht (State.blend ha.le hd.le had hs hs')
  rw [he, exp_log hS] at hr
  exact hr

end ATG.A.CVZ
