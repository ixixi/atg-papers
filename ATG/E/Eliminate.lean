module

public import ATG.E.Endpoint

/-! Integer Fourier--Motzkin elimination. The multiplicity may grow at each
elimination. No LP oracle, real compactness or rational approximation is used. -/

@[expose] public section

namespace ATG.Projective
open Finset
noncomputable section

variable {X : Type} [Fintype X]

abbrev Stock (X : Type) := X → ℕ

def Supports (G : Finset (Stock X × Stock X)) (w : Stock X) : Prop :=
  ∀ m ∈ G, w ⬝ᵥ m.2 ≤ w ⬝ᵥ m.1

def blend (u v : Stock X) (p : Stock X × Stock X) : Stock X :=
  (p.2 ⬝ᵥ u - p.2 ⬝ᵥ v) • p.1 + (p.1 ⬝ᵥ v - p.1 ⬝ᵥ u) • p.2

theorem blend_dot (u v x y s : Stock X) :
    blend u v (x,y) ⬝ᵥ s =
      (y ⬝ᵥ u - y ⬝ᵥ v) * (x ⬝ᵥ s) + (x ⬝ᵥ v - x ⬝ᵥ u) * (y ⬝ᵥ s) := by
  simp only [blend,add_dotProduct,smul_dotProduct]
  rfl

theorem blend_eq {u v x y : Stock X} (hx : x ⬝ᵥ u ≤ x ⬝ᵥ v) (hy : y ⬝ᵥ v ≤ y ⬝ᵥ u) :
    blend u v (x,y) ⬝ᵥ v = blend u v (x,y) ⬝ᵥ u := by
  rw [blend_dot,blend_dot]
  obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le hx
  obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le hy
  rw [ha,hb,Nat.add_sub_cancel_left,Nat.add_sub_cancel_left]
  ring

theorem ratios_cross {a b c d : ℕ} (hb : 0 < b) (hd : 0 < d) :
    (a : ℚ) / b ≤ c / d ↔ a*d ≤ c*b := by
  rw [div_le_div_iff₀ (by exact_mod_cast hb) (by exact_mod_cast hd)]
  norm_cast

set_option maxHeartbeats 900000 in
theorem eliminate_count (P : Finset (Stock X)) (u v s t : Stock X)
    (h₀ : ∀ w ∈ P, w ⬝ᵥ v ≤ w ⬝ᵥ u → w ⬝ᵥ t ≤ w ⬝ᵥ s)
    (h₁ : ∀ x ∈ P, ∀ y ∈ P, x ⬝ᵥ u ≤ x ⬝ᵥ v → y ⬝ᵥ v ≤ y ⬝ᵥ u →
      blend u v (x,y) ⬝ᵥ t ≤ blend u v (x,y) ⬝ᵥ s) :
    ∃ q p : ℕ, 0 < q ∧ ∀ y ∈ P, y ⬝ᵥ (q • t + p • u) ≤ y ⬝ᵥ (q • s + p • v) := by
  classical
  let S := P.filter fun w => w ⬝ᵥ s < w ⬝ᵥ t
  have hp (w) (hw : w ∈ S) : w ⬝ᵥ u < w ⬝ᵥ v :=
    lt_of_not_ge fun hn => (mem_filter.mp hw).2.not_ge (h₀ w (mem_filter.mp hw).1 hn)
  by_cases he : S.Nonempty
  · obtain ⟨x,hx,hmax⟩ := exists_max_image S
      (fun w => ((w ⬝ᵥ t - w ⬝ᵥ s : ℕ) : ℚ) / (w ⬝ᵥ v - w ⬝ᵥ u : ℕ)) he
    let q := x ⬝ᵥ v - x ⬝ᵥ u
    let p := x ⬝ᵥ t - x ⬝ᵥ s
    have hq : 0 < q := Nat.sub_pos_of_lt (hp _ hx)
    have hs : x ⬝ᵥ t = x ⬝ᵥ s + p := (Nat.add_sub_of_le (mem_filter.mp hx).2.le).symm
    refine ⟨q,p,hq,fun y hy => ?_⟩
    simp only [dotProduct_add,dotProduct_smul]
    change q * (y ⬝ᵥ t) + p * (y ⬝ᵥ u) ≤ q * (y ⬝ᵥ s) + p * (y ⬝ᵥ v)
    rcases le_total (y ⬝ᵥ v) (y ⬝ᵥ u) with hu | hv
    · have h := h₁ x (mem_filter.mp hx).1 y hy (hp _ hx).le hu
      rw [blend_dot,blend_dot,hs] at h
      change (y ⬝ᵥ u - y ⬝ᵥ v) * (x ⬝ᵥ s + p) + q * _ ≤ _ + q * _ at h
      obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le hu
      rw [hb,Nat.add_sub_cancel_left,mul_add,mul_comm b p] at h
      rw [hb,mul_add]
      omega
    · by_cases ht : y ⬝ᵥ s < y ⬝ᵥ t
      · have hy' : y ∈ S := mem_filter.mpr ⟨hy,ht⟩
        have h := (ratios_cross (Nat.sub_pos_of_lt (hp y hy')) hq).mp (hmax y hy')
        change _ * q ≤ p * _ at h
        obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le ht.le
        obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le hv
        rw [ha,hb,Nat.add_sub_cancel_left,Nat.add_sub_cancel_left,mul_comm a q] at h
        rw [ha,hb,mul_add,mul_add]
        omega
      · exact Nat.add_le_add (Nat.mul_le_mul_left _ (le_of_not_gt ht)) (Nat.mul_le_mul_left _ hv)
  · refine ⟨1,0,by decide,fun y hy => ?_⟩
    simpa using (le_of_not_gt (fun h => he ⟨y,mem_filter.mpr ⟨hy,h⟩⟩) :
      y ⬝ᵥ t ≤ y ⬝ᵥ s)

variable {C : Stock X → Stock X → Prop}

omit [Fintype X] in
theorem nfold {u v : Stock X} (h₀ : C 0 0)
    (hp : ∀ {a b c d}, C a b → C c d → C (a+c) (b+d))
    (h : C u v) (p : ℕ) : C (p • u) (p • v) := by
  induction p with
  | zero => simpa
  | succ _ ih => simpa only [succ_nsmul] using hp ih h

theorem finite_prices (G : Finset (Stock X × Stock X))
    (h₀ : C 0 0) (hp : ∀ {a b c d}, C a b → C c d → C (a+c) (b+d))
    (h : ∀ m ∈ G, C m.1 m.2) :
    ∃ P : Finset (Stock X), (∀ w ∈ P, Supports G w) ∧
    ∀ s t : Stock X, (∀ w ∈ P, w ⬝ᵥ t ≤ w ⬝ᵥ s) →
      ∃ (k : ℕ) (a b : Stock X), 0 < k ∧ C a b ∧ k • t + a ≤ k • s + b := by
  classical
  induction G using Finset.induction_on with
  | empty =>
    refine ⟨univ.image (fun x : X => Pi.single x 1), fun _ _ _ h => by simp at h,?_⟩
    intro s t ht
    refine ⟨1,0,0,by decide,h₀,fun x => ?_⟩
    simpa [single_dotProduct] using ht _ (mem_image_of_mem _ (mem_univ x))
  | @insert m G _ ih =>
    obtain ⟨u,v⟩ := m
    obtain ⟨P,hP,hc⟩ := ih (fun m hm => h m (mem_insert_of_mem hm))
    let T := (P ∪ (P ×ˢ P).image (blend u v)).filter fun w => w ⬝ᵥ v ≤ w ⬝ᵥ u
    refine ⟨T,?_,?_⟩
    · intro w hw m hm
      obtain ⟨hw,hv⟩ := mem_filter.mp hw
      rcases mem_insert.mp hm with rfl|hm
      · exact hv
      rcases mem_union.mp hw with hw|hw
      · exact hP w hw m hm
      obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp hw
      rw [blend_dot,blend_dot]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ (hP x (mem_product.mp hxy).1 m hm))
        (Nat.mul_le_mul_left _ (hP y (mem_product.mp hxy).2 m hm))
    · intro s t ht
      obtain ⟨q,p,hq,hr⟩ := eliminate_count P u v s t
        (fun w hw hv => ht w (mem_filter.mpr ⟨mem_union_left _ hw,hv⟩))
        (fun x hx y hy hu hv => ht _ (mem_filter.mpr
          ⟨mem_union_right _ (mem_image_of_mem _ (mem_product.mpr ⟨hx,hy⟩ :
            (x,y) ∈ P ×ˢ P)), (blend_eq hu hv).le⟩))
      obtain ⟨k,a,b,hk,ha,hb⟩ := hc _ _ hr
      have hc' : C u v := h _ (mem_insert_self _ _)
      refine ⟨k*q,(k*p) • u + a,(k*p) • v + b,Nat.mul_pos hk hq,
        hp (nfold h₀ hp hc' _) ha,?_⟩
      simpa only [smul_add,← mul_smul,add_assoc] using hb

theorem balance_price (G : Finset (Stock X × Stock X))
    (h₀ : C 0 0) (hp : ∀ {a b c d}, C a b → C c d → C (a+c) (b+d))
    (h : ∀ m ∈ G, C m.1 m.2) (hm : Supports G 1)
    (s t : Stock X) (ht : t ≠ 0) :
    ∃ (w a b : Stock X) (q p : ℕ), Supports G w ∧ 0 < w ⬝ᵥ t ∧
      0 < q ∧ p * (w ⬝ᵥ t) = q * (w ⬝ᵥ s) ∧ C a b ∧ p • t + a ≤ q • s + b := by
  classical
  obtain ⟨P,hP,hc⟩ := finite_prices G h₀ hp h
  let T := (insert 1 P).filter fun w => 0 < w ⬝ᵥ t
  have hone : (1 : Stock X) ∈ T := by
    apply mem_filter.mpr
    refine ⟨mem_insert_self ..,?_⟩
    obtain ⟨x,hx⟩ := Function.ne_iff.mp ht
    simpa [dotProduct] using
      (Nat.pos_of_ne_zero hx).trans_le (single_le_sum
        (fun i _ => Nat.zero_le (t i)) (mem_univ x))
  obtain ⟨w,hw,hmin⟩ := exists_min_image T (fun y => ((y ⬝ᵥ s : ℕ) : ℚ) / (y ⬝ᵥ t)) ⟨1,hone⟩
  have hw' := (mem_filter.mp hw).2
  have htest (y : Stock X) (hy : y ∈ P) :
      y ⬝ᵥ ((w ⬝ᵥ s) • t) ≤ y ⬝ᵥ ((w ⬝ᵥ t) • s) := by
    rw [dotProduct_smul,dotProduct_smul]
    change (w ⬝ᵥ s) * (y ⬝ᵥ t) ≤ (w ⬝ᵥ t) * (y ⬝ᵥ s)
    rw [mul_comm (w ⬝ᵥ t)]
    rcases Nat.eq_zero_or_pos (y ⬝ᵥ t) with he|he
    · simp [he]
    exact (ratios_cross hw' he).mp (hmin y (mem_filter.mpr ⟨mem_insert_of_mem hy,he⟩))
  obtain ⟨k,a,b,hk,ha,hb⟩ := hc _ _ htest
  refine ⟨w,a,b,k*(w ⬝ᵥ t),k*(w ⬝ᵥ s),?_,hw',Nat.mul_pos hk hw',by ring,ha,?_⟩
  · rcases mem_insert.mp (mem_filter.mp hw).1 with rfl|hw
    · exact hm
    · exact hP w hw
  · simpa only [mul_smul] using hb

end
end ATG.Projective
