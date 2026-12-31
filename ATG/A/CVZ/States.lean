module

public import ATG.A.CVZ.Probability

/-! Orthogonal slices give the marginal spectra in a choice of eigenbases.
We allow all rectangular local maps. -/

@[expose] public section
noncomputable section
namespace ATG.A.CVZ
open Finset Real
open scoped ComplexConjugate Classical

variable {I J K L M N A B C D E F : Type}
  [Fintype I] [Fintype J] [Fintype K] [Fintype L] [Fintype M] [Fintype N]
  [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E] [Fintype F]

def cycle (X : Triple I J K) : Triple J K I := fun j k i => X i j k

def rowGram (X : Triple I J K) (i u : I) : ℂ := ∑ j, ∑ k, X i j k * conj (X u j k)

def Rows (X : Triple I J K) (p : I → ℝ) : Prop :=
  ∀ i u, rowGram X i u = (if i = u then (p i : ℂ) else 0)

structure State (X : Triple I J K) (p : I → ℝ) (q : J → ℝ) (r : K → ℝ) : Prop where
  first : Prob p
  second : Prob q
  third : Prob r
  rows₁ : Rows X p
  rows₂ : Rows (cycle X) q
  rows₃ : Rows (cycle (cycle X)) r

theorem State.cycle {X : Triple I J K} {p : I → ℝ} {q : J → ℝ} {r : K → ℝ}
    (h : State X p q r) : State (CVZ.cycle X) q r p :=
  ⟨h.second,h.third,h.first,h.rows₂,h.rows₃,h.rows₁⟩

theorem State.nonzero {X : Triple I J K} {p : I → ℝ} {q : J → ℝ} {r : K → ℝ}
    (h : State X p q r) : X ≠ 0 := by
  intro hx
  have he : ∀ i, p i = 0 := by
    intro i
    simpa [rowGram, hx, eq_comm] using h.rows₁ i i
  simpa [he] using h.first.total

def reach (X : Triple I J K) (Y : Triple A B C) : Prop :=
  ∃ (a : A → I → ℂ) (b : B → J → ℂ) (c : C → K → ℂ), localImage a b c X = Y

theorem reach.refl (X : Triple I J K) : reach X X := by
  classical
  refine ⟨delta,delta,delta,?_⟩
  funext i j k
  simp [localImage,delta,ite_mul]

theorem compose_sum (f : A → I → ℂ) (g : A → ℂ) (v : I → ℂ) :
    ∑ a, g a * ∑ i, f a i * v i = ∑ i, (∑ a, g a * f a i) * v i := by
  simp only [mul_sum,sum_mul,mul_assoc]
  rw [sum_comm]

theorem interchange (a : I → ℂ) (b : J → ℂ) (f : I → J → ℂ) :
    ∑ i, a i * ∑ j, b j * f i j = ∑ j, b j * ∑ i, a i * f i j := by
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => mul_left_comm _ _ _

omit [Fintype D] [Fintype E] [Fintype F] in
theorem local_comp (a : A → I → ℂ) (b : B → J → ℂ) (c : C → K → ℂ)
    (d : D → A → ℂ) (e : E → B → ℂ) (f : F → C → ℂ) (X : Triple I J K) :
    localImage d e f (localImage a b c X) =
      localImage (fun i j => ∑ u, d i u * a u j)
        (fun i j => ∑ u, e i u * b u j) (fun i j => ∑ u, f i u * c u j) X := by
  funext i j k
  unfold localImage
  simp_rw [interchange (f k) (a _)]
  simp_rw [interchange (e j) (a _), compose_sum a (d i)]
  simp_rw [interchange (f k) (b _), compose_sum b (e j), compose_sum c (f k)]

omit [Fintype D] [Fintype E] [Fintype F] in
theorem reach.trans {X : Triple I J K} {Y : Triple A B C} {Z : Triple D E F}
    (h : reach X Y) (h' : reach Y Z) : reach X Z := by
  obtain ⟨a,b,c,rfl⟩ := h
  obtain ⟨d,e,f,rfl⟩ := h'
  exact ⟨_,_,_, (local_comp a b c d e f X).symm⟩

theorem reach.scale {X : Triple I J K} {Y : Triple A B C}
    (h : reach X Y) (s : ℂ) : reach X (s • Y) := by
  classical
  exact h.trans ⟨_,_,_,image_scale s Y⟩

theorem sum_product (f : I → ℂ) (g : L → ℂ) :
    ∑ i : I × L, f i.1 * g i.2 = (∑ i, f i) * ∑ i, g i := by
  simp [Fintype.sum_prod_type, ← mul_sum, ← sum_mul]

theorem contract_product (a f : I → ℂ) (b g : L → ℂ) :
    ∑ i : I × L, a i.1 * b i.2 * (f i.1 * g i.2) =
      (∑ i, a i * f i) * ∑ i, b i * g i := by
  simp_rw [mul_mul_mul_comm (a _) (b _) (f _) (g _)]
  exact sum_product (fun i => a i * f i) (fun i => b i * g i)

omit [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E] [Fintype F] in
theorem reach.product {X : Triple I J K} {Y : Triple A B C}
    {X' : Triple L M N} {Y' : Triple D E F}
    (h : reach X Y) (h' : reach X' Y') : reach (grouped X X') (grouped Y Y') := by
  obtain ⟨a,b,c,rfl⟩ := h
  obtain ⟨d,e,f,rfl⟩ := h'
  refine ⟨fun i j => a i.1 j.1 * d i.2 j.2, fun i j => b i.1 j.1 * e i.2 j.2,
    fun i j => c i.1 j.1 * f i.2 j.2, ?_⟩
  funext i j k
  simp only [grouped, localImage]
  simp_rw [← contract_product]

omit [Fintype I] [Fintype L] in
theorem rowGram_product (X : Triple I J K) (Y : Triple L M N) (i u : I × L) :
    rowGram (grouped X Y) i u = rowGram X i.1 u.1 * rowGram Y i.2 u.2 := by
  simp only [rowGram, grouped, map_mul]
  rw [← sum_product]
  apply sum_congr rfl
  intro j _
  rw [← sum_product]
  exact sum_congr rfl fun _ _ => mul_mul_mul_comm _ _ _ _

omit [Fintype I] [Fintype L] in
theorem Rows.product {X : Triple I J K} {Y : Triple L M N} {p : I → ℝ} {s : L → ℝ}
    (h : Rows X p) (h' : Rows Y s) : Rows (grouped X Y) (independent p s) := by
  rintro ⟨i,j⟩ ⟨k,l⟩
  rw [rowGram_product, h, h']
  by_cases e : i = k <;> by_cases f : j = l <;> simp [independent, e, f]

theorem State.product {X : Triple I J K} {Y : Triple L M N}
    {p : I → ℝ} {q : J → ℝ} {r : K → ℝ} {s : L → ℝ} {t : M → ℝ} {u : N → ℝ}
    (h : State X p q r) (h' : State Y s t u) :
    State (grouped X Y) (independent p s) (independent q t) (independent r u) :=
  ⟨h.first.independent h'.first, h.second.independent h'.second, h.third.independent h'.third,
   h.rows₁.product h'.rows₁, h.rows₂.product h'.rows₂, h.rows₃.product h'.rows₃⟩

def blocks (a : A → I → ℂ) (d : D → L → ℂ) : A ⊕ D → I ⊕ L → ℂ
  | .inl i, .inl j => a i j
  | .inr i, .inr j => d i j
  | _, _ => 0

omit [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E] [Fintype F] in
theorem reach.direct {X : Triple I J K} {Y : Triple A B C}
    {X' : Triple L M N} {Y' : Triple D E F}
    (h : reach X Y) (h' : reach X' Y') : reach (blockSum X X') (blockSum Y Y') := by
  obtain ⟨a,b,c,rfl⟩ := h
  obtain ⟨d,e,f,rfl⟩ := h'
  refine ⟨blocks a d, blocks b e, blocks c f, ?_⟩
  funext i j k
  rcases i with i|i <;> rcases j with j|j <;> rcases k with k|k <;>
    simp [localImage, blockSum, blocks, Fintype.sum_sum_type]

def blend (a b : ℝ) (X : Triple I J K) (Y : Triple L M N) :=
  blockSum ((√a : ℂ) • X) ((√b : ℂ) • Y)

omit [Fintype I] [Fintype J] [Fintype K] [Fintype L] [Fintype M] [Fintype N] in
theorem cycle_blend (a b : ℝ) (X : Triple I J K) (Y : Triple L M N) :
    cycle (blend a b X Y) = blend a b (cycle X) (cycle Y) := by
  funext i j k
  rcases i with i|i <;> rcases j with j|j <;> rcases k with k|k <;> rfl

omit [Fintype I] in
theorem rowGram_scale {a : ℝ} (ha : 0 ≤ a) (X : Triple I J K) (i u : I) :
    rowGram ((√a : ℂ) • X) i u = a * rowGram X i u := by
  simp only [rowGram, Pi.smul_apply, smul_eq_mul, map_mul, Complex.conj_ofReal, mul_sum]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  rw [mul_mul_mul_comm, ← sq, ← Complex.ofReal_pow, sq_sqrt ha]

omit [Fintype I] [Fintype L] in
theorem Rows.blend {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {X : Triple I J K} {Y : Triple L M N} {p : I → ℝ} {s : L → ℝ}
    (h : Rows X p) (h' : Rows Y s) :
    Rows (CVZ.blend a b X Y) (mixture a b p s) := by
  rintro (i|i) (j|j)
  · have e : rowGram (CVZ.blend a b X Y) (.inl i) (.inl j) =
        rowGram ((√a : ℂ) • X) i j := by
      simp [rowGram,CVZ.blend,blockSum,Fintype.sum_sum_type]
    rw [e, rowGram_scale ha, h i j]
    simp [mixture, mul_ite]
  · simp [rowGram,CVZ.blend,blockSum,Fintype.sum_sum_type]
  · simp [rowGram,CVZ.blend,blockSum,Fintype.sum_sum_type]
  · have e : rowGram (CVZ.blend a b X Y) (.inr i) (.inr j) =
        rowGram ((√b : ℂ) • Y) i j := by
      simp [rowGram,CVZ.blend,blockSum,Fintype.sum_sum_type]
    rw [e, rowGram_scale hb, h' i j]
    simp [mixture, mul_ite]

theorem State.blend {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1)
    {X : Triple I J K} {Y : Triple L M N}
    {p : I → ℝ} {q : J → ℝ} {r : K → ℝ} {s : L → ℝ} {t : M → ℝ} {u : N → ℝ}
    (h : State X p q r) (h' : State Y s t u) :
    State (CVZ.blend a b X Y) (mixture a b p s) (mixture a b q t) (mixture a b r u) := by
  refine ⟨Prob.mixture ha hb hab h.first h'.first, Prob.mixture ha hb hab h.second h'.second,
    Prob.mixture ha hb hab h.third h'.third, Rows.blend ha hb h.rows₁ h'.rows₁, ?_, ?_⟩
  · rw [cycle_blend]
    exact Rows.blend ha hb h.rows₂ h'.rows₂
  · rw [cycle_blend, cycle_blend]
    exact Rows.blend ha hb h.rows₃ h'.rows₃

end ATG.A.CVZ
