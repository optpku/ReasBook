/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Nat.Basic

/-! # Source bullet1: the Fig3.1 line4 estimate is at most two above the true
quotient digit. R is the WHOLE current (ell+1)-digit block, not just its top two
digits. Dividing by B^(ell-1) extracts the high-order blocks of R and b. -/

@[expose] public section

namespace ANT.Ch3

def line4Estimate (B ell R b : ℕ) : ℕ :=
  (R / B ^ (ell - 1)) / (b / B ^ (ell - 1))

theorem exercise_3_7_4 (B ell R b : ℕ) (hB : 1 < B) (hell : 0 < ell)
    (hb : B ^ (ell - 1) ≤ b) (hblen : b < B ^ ell)
    (hnormal : B ≤ 2 * (b / B ^ (ell - 1))) (hblock : R < b * B) :
    R / b ≤ line4Estimate B ell R b ∧ line4Estimate B ell R b ≤ R / b + 2 := by sorry

end ANT.Ch3

end
