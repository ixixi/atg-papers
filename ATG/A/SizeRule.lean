module

public import ATG.A.Probes

/-! Integer size threshold for a rational probe. -/

@[expose] public section
namespace ATG.A

def roundUp (a b : ℕ) := (a + b - 1) / b

theorem roundUp_le {a b c : ℕ} (hb : 0 < b) : roundUp a b ≤ c ↔ a ≤ b * c := by
  rw [roundUp,← Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul hb,Nat.succ_mul,mul_comm c b]
  omega

theorem le_mul_roundUp (a : ℕ) {b : ℕ} (hb : 0 < b) : a ≤ b * roundUp a b :=
  (roundUp_le hb).mp le_rfl

def sizeThreshold (h q : ℕ) := min (2^q) (3^h * roundUp (3^(q-h)) (2^h))

theorem third_threshold : sizeThreshold 1 3 = 8 := by decide

end ATG.A
