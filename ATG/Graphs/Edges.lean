module

public import ATG.Graphs.ListCopy

/-! An incidence tensor with its edge leg in the middle. The first
and middle sites can both read the table name. -/

@[expose] public section
noncomputable section
namespace ATG.Graphs
open ATG.A Finset
open scoped Classical

variable {I J E A B D W : Type} {f : Evaluation} {L R : ℕ}

def edges (l : E → I) (r : E → J) : Triple I E J :=
  fun i e j => if i = l e ∧ j = r e then 1 else 0

variable [Fintype I] [Fintype J] [Fintype E] [Fintype A] [Fintype B] [Fintype D]

theorem edges_le (hm : MonotoneLocal f) (l : E → I) (r : E → J)
    (a : D → A) (b : D → B) (p : D → E)
    (ha : ∀ d d', l (p d) = l (p d') → a d = a d')
    (hb : ∀ d d', r (p d) = r (p d') → b d = b d') :
    f (edges a b) ≤ f (edges l r) := by
  let U := fun x i => if ∃ d, a d = x ∧ l (p d) = i then (1:ℂ) else 0
  let V := fun y j => if ∃ d, b d = y ∧ r (p d) = j then (1:ℂ) else 0
  have hu (x d) : U x (l (p d)) = if x = a d then 1 else 0 := by
    simp only [U, show (∃ e, a e = x ∧ l (p e) = l (p d)) ↔ x = a d from
      ⟨fun ⟨e,h,k⟩ => h.symm.trans (ha _ _ k),fun h => ⟨d,h.symm,rfl⟩⟩]
  have hv (y d) : V y (r (p d)) = if y = b d then 1 else 0 := by
    simp only [V, show (∃ e, b e = y ∧ r (p e) = r (p d)) ↔ y = b d from
      ⟨fun ⟨e,h,k⟩ => h.symm.trans (hb _ _ k),fun h => ⟨d,h.symm,rfl⟩⟩]
  have he : edges a b = localImage U (fun d => delta (p d)) V (edges l r) := by
    funext x d y
    simp only [localImage,delta,ite_mul,one_mul,zero_mul,Fintype.sum_ite_eq]
    simp [edges,ite_and,mul_ite,hu,hv]
    grind
  rw [he]
  exact hm _ _ _ _

theorem edges_mul (hp : Multiplicative f) (l : E → I) (r : E → J)
    (a : D → A) (b : D → B) :
    f (edges (Prod.map l a) (Prod.map r b)) = f (edges l r) * f (edges a b) := by
  have he : edges (Prod.map l a) (Prod.map r b) = grouped (edges l r) (edges a b) := by
    funext ⟨i,x⟩ ⟨e,d⟩ ⟨j,y⟩
    simp [edges,grouped,mul_ite]
    grind
  rw [he]
  exact hp _ _

theorem edges_wire (hf : LocalRules f) (hp : Multiplicative f)
    (l : E → I) (r : E → J) (L : ℕ) :
    f (edges (Prod.map l (id : Fin L → Fin L)) (fun d => r d.1)) =
      f (edges l r) * (L:ℝ)^(2/3:ℝ) := by
  have he : f (edges (Prod.map l (id : Fin L → Fin L)) (fun d => r d.1)) =
      f (grouped (edges l r) (wire (Fin L))) := by
    apply price_relabel hf.1 _ _ (Equiv.refl _) (Equiv.refl _) (Equiv.prodPUnit _).symm
    rintro ⟨i,t⟩ ⟨e,u⟩ j
    simp [grouped,edges,wire,delta,ite_mul]
    grind
  have hw : f (wire (Fin L)) = (L:ℝ)^(2/3:ℝ) := by simpa using hf.2.2 (Fin L)
  rw [he, ← hw]
  exact hp _ _

variable [Fintype W]

theorem edges_blocks (hf : LocalRules f) (hp : Multiplicative f)
    (l : E → I) (r : E → J) (W : Type) [Fintype W] :
    f (edges (Prod.map l (id : W → W)) (Prod.map r (id : W → W))) =
      f (edges l r) * Fintype.card W := by
  have he : edges (id : W → W) id = listTensor (1 : Matrix W W ℂ) := by
    funext i j k
    simp [edges,listTensor,Matrix.one_apply]
    grind
  rw [edges_mul hp, he]
  exact congrArg (f (edges l r) * ·) (triple_diagonal hf W)

theorem edges_transfer (hf : LocalRules f) (hp : Multiplicative f) (hR : 0 < R)
    (l : E → I) (r : E → J) (a : D → A) (b : D → B)
    (p : D → E) (w : A → W) (u : I → Finset W) (v : J → Finset W)
    (hu : ∀ i, (u i).card ≤ L) (hv : ∀ j, (v j).card ≤ R)
    (ha : ∀ d d', l (p d) = l (p d') → w (a d) = w (a d') → a d = a d')
    (hb : ∀ d d', r (p d) = r (p d') → w (a d) = w (a d') → b d = b d')
    (hmem : ∀ d, w (a d) ∈ u (l (p d)) ∧ w (a d) ∈ v (r (p d))) :
    f (edges a b) ≤ f (edges l r) * (L:ℝ)^(2/3:ℝ) * (R:ℝ)^(1/3:ℝ) := by
  let e := Fintype.equivFin W
  let code := fun i => (Fintype.equivFin (u i)).toEmbedding.trans
    (Fin.castLEEmb (by simpa using hu i : Fintype.card (u i) ≤ L))
  let t := fun d => code (l (p d)) ⟨w (a d),(hmem d).1⟩
  have ht : f (edges a (r ∘ p)) ≤ f (edges l r) * (L:ℝ)^(2/3:ℝ) := by
    rw [← edges_wire hf hp l r L]
    apply edges_le hf.1 _ _ _ _ (fun d => (p d,t d)) _ (by intros; assumption)
    intro d d' h
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
    apply ha _ _ h₁
    have eq (i i' : I) (v : u i) (v' : u i') (h : i = i') (h' : code i v = code i' v') :
        (v:W) = (v':W) := by
      subst i'
      exact congrArg Subtype.val ((code i).injective h')
    exact eq _ _ _ _ h₁ h₂
  let w' := e ∘ w
  let b' := fun d => (r (p d),w' (a d))
  have he : edges a b' = appendLabel (edges a (r ∘ p)) w' := by
    funext i d j
    by_cases hi : i = a d
    · simp [edges,appendLabel,hi,b',Prod.ext_iff]
      grind
    simp [edges,appendLabel,hi]
  have hy : f (edges a b) ≤ f (edges a b') :=
    edges_le hf.1 _ _ _ _ id (fun _ _ h => h) fun d d' h =>
      hb d d' (congrArg Prod.fst h) (e.injective (congrArg Prod.snd h))
  rw [he] at hy
  have hx := copy_from_list (by norm_num : (1:ℝ)/3 < 1) (original_weight.mpr ⟨hf,hp⟩)
    hR (edges a (r ∘ p)) w' (w' ∘ a) (r ∘ p) (fun j => (v j).image e)
    (fun j => card_image_le.trans (hv j)) (by
      intro i d j hn
      have h : i = a d ∧ j = r (p d) := by simpa [edges] using hn
      obtain ⟨rfl,rfl⟩ := h
      exact ⟨rfl,rfl,mem_image.mpr ⟨_,(hmem d).2,rfl⟩⟩)
  exact (hy.trans hx).trans (mul_le_mul_of_nonneg_right ht (by positivity))

end ATG.Graphs
