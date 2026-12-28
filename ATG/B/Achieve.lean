module

public import ATG.B.Lengths

/-! Budgets and logarithmic lower estimates for success. -/
@[expose] public section
noncomputable section
namespace ATG.B.Scale
open Real Filter Atoms Crown
open scoped Topology

variable {p c : ℝ} {n m k r t : ℕ} (P : Law)

theorem px : P.x < 1 := by linarith [P.hz,P.hy,P.total]
theorem py : P.y < 1 := by linarith [P.hz,P.hx,P.total]
theorem pz : P.z < 1 := by linarith [P.hx,P.hy,P.total]

def cost (p : ℝ) := p * log P.x + (1-p) * log P.y
def power (p : ℝ) := 1 + cost P p / binEntropy p

def extraCost := log P.x + 5*log P.y + 2*log P.z

def K (p : ℝ) := -(M p * cost P p + D * extraCost P)
def width (p : ℝ) := M p + 6*D

theorem posD : 0 < D := by unfold D; have := log_pos (by norm_num : (1:ℝ) < 2); positivity

theorem posM (hp : 0 < p) (hq : p < 1) : 0 < M p := by
  unfold M; have := binEntropy_pos hp hq; positivity

theorem cost_neg (hp : 0 < p) (hq : p < 1) : cost P p < 0 :=
  add_neg (mul_neg_of_pos_of_neg hp (log_neg P.hx (px P)))
    (mul_neg_of_pos_of_neg (sub_pos.mpr hq) (log_neg P.hy (py P)))

theorem extraCost_neg : extraCost P < 0 := by
  unfold extraCost
  linarith [log_neg P.hx (px P),log_neg P.hy (py P),log_neg P.hz (pz P)]

theorem posK (hp : 0 < p) (hq : p < 1) : 0 < K P p :=
  neg_pos.mpr (add_neg (mul_neg_of_pos_of_neg (posM hp hq) (cost_neg P hp hq))
    (mul_neg_of_pos_of_neg posD (extraCost_neg P)))

theorem log_mass (P : Law) (t a b : ℕ) :
    log (mass P t a b) = a*log P.x + b*log P.y + (↑(t-a-b:ℕ):ℝ)*log P.z := by
  have := P.hx
  have := P.hy
  have := P.hz
  unfold mass
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow,log_pow]

theorem estimate (hp : 0 < p) (hk : k = weight p m) (hk' : k < m) (hr : 1 ≤ r) :
    m * cost P p + r * extraCost P ≤ log (mass P (m+6*r) (k+r) (m-k-1+4*r)) := by
  have he : (k:ℝ) ≤ m*p := hk.symm ▸ (Nat.floor_le (by positivity : 0 ≤ (m:ℝ)*p))
  have hf : (m:ℝ)*p < k+1 := hk.symm ▸ Nat.lt_floor_add_one _
  have hx : (↑(k+r:ℕ):ℝ) ≤ m*p+r := by push_cast; linarith
  have hy : (↑(m-k-1+4*r:ℕ):ℝ) ≤ m*(1-p)+5*r := by
    rw [Nat.cast_add,Nat.cast_sub (by omega),Nat.cast_sub hk'.le]
    push_cast
    linarith [show (0:ℝ) ≤ r by positivity]
  have hz : (↑(m+6*r-(k+r)-(m-k-1+4*r):ℕ):ℝ) ≤ 2*r := by
    exact_mod_cast (show m+6*r-(k+r)-(m-k-1+4*r) ≤ 2*r by omega)
  unfold cost extraCost
  rw [log_mass]
  linarith only [mul_le_mul_of_nonpos_right hx (log_neg P.hx (px P)).le,
    mul_le_mul_of_nonpos_right hy (log_neg P.hy (py P)).le,
    mul_le_mul_of_nonpos_right hz (log_neg P.hz (pz P)).le]

theorem achieve (hp : 0 < p) (hq : p < 1) :
    ∀ᶠ n in atTop, ∃ (t : ℕ) (s : ℝ), 0 < s ∧ Win P n t s ∧
      (t:ℝ) ≤ L n/binEntropy p + width p * R n ∧
      power P p * L n - K P p * R n ≤ log s := by
  filter_upwards [construction hp hq,growth hp hq] with n h g
  obtain ⟨h₀,hn,_,_,hm,hr,hk,hd⟩ := h
  let m := blocks p n
  let k := weight p m
  let r := extra m
  have h1 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h2 : 2 ≤ m := by exact_mod_cast g.2.2.2.1
  have h3 : 1 ≤ r := Nat.clog_pos (by decide : 1 < 2) h2
  refine ⟨_,_,mul_pos (mul_pos (by norm_num) h1) (mass_pos _ _ _ _),realize hn hd P,?_,?_⟩
  · unfold width
    push_cast
    linarith
  · rw [log_mul (by positivity) (mass_pos _ _ _ _).ne',log_mul (by norm_num) h1.ne']
    have h := estimate P hp (show k = weight p m from rfl) hk h3
    have h₁ := mul_le_mul_of_nonpos_right hm (cost_neg P hp hq).le
    have h₂ := mul_le_mul_of_nonpos_right hr (extraCost_neg P).le
    have he : power P p * L n - K P p * R n = L n +
        (L n / binEntropy p + M p * R n) * cost P p + D * R n * extraCost P := by
      unfold power K; ring
    rw [he]
    change L n + _ + _ ≤ log 2 + L n +
      log (mass P (m+6*r) (k+r) (m-k-1+4*r))
    linarith only [h,h₁,h₂,log_pos (by norm_num : (1:ℝ)<2)]

def minimum (n : ℕ) := sInf (sizes P n)

theorem samples :
    ∀ᶠ n in atTop, IsLeast (sizes P n) (minimum P n) ∧
      L n + R n / 2 - corr 2⁻¹ ≤ minimum P n * log 2 ∧
      (minimum P n:ℝ) ≤ L n/log 2 + width 2⁻¹ * R n := by
  filter_upwards [achieve P (by norm_num : (0:ℝ)<2⁻¹) (by norm_num),eventually_ge_atTop 9]
      with n h hn
  obtain ⟨t,s,hs,w,ht,_⟩ := h
  have he : t ∈ sizes P n := ⟨s,hs,w⟩
  have hl : IsLeast (sizes P n) (minimum P n) :=
    ⟨Nat.sInf_mem ⟨_,he⟩,fun _ h => Nat.sInf_le h⟩
  rw [binEntropy_two_inv] at ht
  exact ⟨hl,sample_lower hn hl.1,(Nat.cast_le.mpr (hl.2 he)).trans ht⟩

def capped (c : ℝ) (n : ℕ) := sSup {s | ∃ t : ℕ, (t:ℝ) ≤ c*L n ∧ Win P n t s}

theorem lower :
    ∀ {p : ℝ}, 0 < p → p < 1 → ∀ᶠ n in atTop, 0 < best P n ∧
      power P p * L n - K P p * R n ≤ log (best P n) := by
  intro p hp hq
  filter_upwards [achieve P hp hq] with n h
  obtain ⟨t,s,hs,w,_,he⟩ := h
  exact ⟨hs.trans_le (win_le_best w),he.trans (log_le_log hs (win_le_best w))⟩

theorem near (hp : 0 < p) (hq : p < 1) {r : ℝ} (hr : r < power P p)
    (hc : 1/binEntropy p < c) :
    ∀ᶠ n in atTop, 0 < capped P c n ∧ r < log (capped P c n) / L n := by
  have hm : Tendsto (fun n => 1/binEntropy p + width p * (R n / L n)) atTop
      (𝓝 (1/binEntropy p)) := by simpa using small.const_mul (width p) |>.const_add (1/binEntropy p)
  have hs : Tendsto (fun n => power P p - K P p * (R n / L n)) atTop
      (𝓝 (power P p)) := by simpa using tendsto_const_nhds.sub (small.const_mul (K P p))
                                    (a := power P p)
  filter_upwards [achieve P hp hq,hm.eventually (gt_mem_nhds hc),hs.eventually (lt_mem_nhds hr),
    largeL.eventually (eventually_gt_atTop 0)] with n h hw hv hl
  obtain ⟨t,s,hp,w,ht,he⟩ := h
  have hu := mul_lt_mul_of_pos_right hw hl
  have ha := mul_lt_mul_of_pos_right hv hl
  rw [add_mul,mul_assoc,div_mul_cancel₀ _ hl.ne',one_div,inv_mul_eq_div] at hu
  rw [sub_mul,mul_assoc,div_mul_cancel₀ _ hl.ne'] at ha
  have hh : s ≤ capped P c n := le_csSup
    ⟨1,by rintro _ ⟨_,_,w⟩; exact (win_bounds w).2⟩ ⟨t,ht.trans hu.le,w⟩
  exact ⟨hp.trans_le hh,(lt_div_iff₀ hl).mpr ((ha.trans_le he).trans_le (log_le_log hp hh))⟩

end ATG.B.Scale
