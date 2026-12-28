module

public import ATG.E.Threshold

/-! One and two digits with a single copy. -/

@[expose] public section

namespace ATG.Projective
open Finset Matrix
noncomputable section

variable {K : Type*} [Field K] {D : Letter → Plane K} {n : ℕ}

def oneLetter (f : Fin 4 → Letter) (w : Word 1 4) : Triple := (f (w 0),0,0)

def twoLetters (f : Fin 4 → Letter) (w : Word 2 4) : Triple := (f (w 0),f (w 1),0)

def firstPairs : List Step :=
  [⟨0,4,0,.pair 0 1 3⟩,⟨1,4,0,.pair 0 1 3⟩]

def lastPairs : List Step :=
  [⟨1,3,0,.pair 4 5 2⟩,⟨0,3,0,.pair 4 5 2⟩]

def shortSource {n : ℕ} (f : (Fin 4 → Letter) → Word n 4 → Triple) :=
  census fun p : Bool × Word n 4 => f (srcLetter p.1) p.2

def shortTarget {n : ℕ} (f : (Fin 4 → Letter) → Word n 4 → Triple) :=
  census (f tgtLetter)

def middlePair := shortSource twoLetters - tally Step.used firstPairs + tally Step.made firstPairs

def afterPair := middlePair - tally Step.used lastPairs + tally Step.made lastPairs

set_option maxHeartbeats 5000000 in
theorem one_cover : shortTarget oneLetter ≤ shortSource oneLetter := by
  rintro ⟨a,b,c⟩
  revert a b c
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem two_cover :
    stageOK firstPairs (shortSource twoLetters) middlePair ∧
    stageOK lastPairs middlePair afterPair ∧ shortTarget twoLetters ≤ afterPair := by
  refine ⟨?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · rintro ⟨a,b,c⟩
    revert a b c
    decide +kernel

theorem trim_words {s t : Triple → ℕ} (h : t ≤ s) : Realizes K (direction D) s t := by
  have hh : Realizes K (direction D) (s-t) 0 := by
    obtain ⟨X,_,_,_,f,_,hf,_⟩ := realizes_keep (direction D) (s-t) (K := K)
    refine ⟨X,Empty,inferInstance,inferInstance,f,Empty.elim,hf,?_,0,0,fun i => i.elim⟩
    ext
    simp [census]
  have he : s-t+t = s := funext fun x => Nat.sub_add_cancel (h x)
  simpa only [he,zero_add] using hh.parallel (realizes_keep _ t)

variable {x y : Fin 4 → Plane K}

theorem short_exact_from (hx : Configuration (m := 4) (K := K) x)
    (hy : Configuration y) (f : (Fin 4 → Letter) → Word n 4 → Triple)
    (h : Realizes K (direction (alphabet hx hy)) (shortSource f) (shortTarget f))
    (M : Space K 3 →ₗ[K] Space K n)
    (he : ∀ g w, M (direction (alphabet hx hy) (f g w)) =
      grid (fun _ => alphabet hx hy ∘ g) w) :
    ∃ A B : Bool → Matrix (Word n 4) (Word n 4) K,
      diagonal (grid (fun _ : Fin n => y)) =
        ∑ i, image (grid (fun _ => align hx hy i ∘ x)) (A i) (B i) := by
  have ha (i a) : ∃ c : K, alphabet hx hy (srcLetter i a) = c • align hx hy i (x a) := by
    fin_cases a
    · cases i <;> exact align_zero hx hy _
    · cases i <;> exact align_one hx hy _
    · refine ⟨1,?_⟩
      rw [one_smul]
      cases i
      · exact (align_two hx hy false).symm
      · exact (align_two hx hy true).symm
    · refine ⟨1,?_⟩
      rw [one_smul]
      cases i <;> rfl
  choose c hc using ha
  have hy' : alphabet hx hy ∘ tgtLetter = y := by funext a; fin_cases a <;> rfl
  have hm := (h.on_labels (f := fun p : Bool × Word n 4 => f (srcLetter p.1) p.2)
    (g := f tgtLetter) rfl rfl).map M
  simp only [Function.comp_def,he] at hm
  apply Moves.split (v := fun i => grid (fun _ => align hx hy i ∘ x))
  conv_rhs => rw [← hy']
  apply Moves.compose _ hm
  apply moves_relabel (Equiv.refl _) (fun p => ∏ j, c p.1 (p.2 j))
  intro p
  exact grid_scale (align hx hy p.1 ∘ x) (alphabet hx hy ∘ srcLetter p.1) (c p.1) (hc p.1) p.2

def letterProject (j : Bool) (r : K) : Space K 3 →ₗ[K] Space K 1 where
  toFun z k := z ![k 0,j,j] / (r*r)
  map_add' a b := by funext; simp [add_div]
  map_smul' c a := by funext; simp [mul_div_assoc]

def pairProject (j : Bool) (r : K) : Space K 3 →ₗ[K] Space K 2 where
  toFun z k := z ![k 0,k 1,j] / r
  map_add' a b := by funext; simp [add_div]
  map_smul' c a := by funext; simp [mul_div_assoc]

theorem one_exact (hx : Configuration x) (hy : Configuration y) :
    ∃ A B : Bool → Matrix (Word 1 4) (Word 1 4) K,
      diagonal (grid (fun _ : Fin 1 => y)) =
        ∑ i, image (grid (fun _ => align hx hy i ∘ x)) (A i) (B i) := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp (hy.1 0)
  have hn : alphabet hx hy 0 j ≠ 0 := hj
  refine short_exact_from hx hy oneLetter (trim_words one_cover)
    (letterProject j (alphabet hx hy 0 j)) ?_
  intro g w
  funext k
  simp [letterProject,oneLetter,direction,grid,tensor,mul_assoc,hn]

theorem two_exact (hx : Configuration x) (hy : Configuration y) (hne : ¬ Equivalent x y) :
    ∃ A B : Bool → Matrix (Word 2 4) (Word 2 4) K,
      diagonal (grid (fun _ : Fin 2 => y)) =
        ∑ i, image (grid (fun _ => align hx hy i ∘ x)) (A i) (B i) := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp (hy.1 0)
  have hn : alphabet hx hy 0 j ≠ 0 := hj
  have hd := alphabet_six hx hy hne
  have hm := ((stage_realizes hd two_cover.1).compose
    (stage_realizes hd two_cover.2.1)).compose (trim_words two_cover.2.2)
  refine short_exact_from hx hy twoLetters hm (pairProject j (alphabet hx hy 0 j)) ?_
  intro g w
  funext k
  simp [pairProject,twoLetters,direction,grid,tensor,Fin.prod_univ_two,hn]

end
end ATG.Projective
