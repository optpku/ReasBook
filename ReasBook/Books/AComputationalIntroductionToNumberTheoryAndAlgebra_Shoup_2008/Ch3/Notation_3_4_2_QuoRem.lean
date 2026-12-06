/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Int.Basic

/-!
# Floor quotient and its remainder

For a nonzero signed divisor, the quotient is floor division and the remainder has the
sign of the divisor (or is zero). The source digit algorithms use the positive divisor B.
-/

public section

namespace Ch3

@[expose] def QuoRem (x y : ℤ) : ℤ × ℤ := (Int.fdiv x y, Int.fmod x y)

theorem QuoRem_def (x y : ℤ) : QuoRem x y = (Int.fdiv x y, Int.fmod x y) := rfl

theorem QuoRem_fst (x y : ℤ) : (QuoRem x y).1 = Int.fdiv x y := rfl

theorem QuoRem_snd (x y : ℤ) : (QuoRem x y).2 = Int.fmod x y := rfl

theorem QuoRem_spec (x y : ℤ) (hy : 0 < y) :
    (QuoRem x y).1 * y + (QuoRem x y).2 = x ∧
      0 ≤ (QuoRem x y).2 ∧ (QuoRem x y).2 < y :=
  sorry

theorem QuoRem_spec_neg (x y : ℤ) (hy : y < 0) :
    (QuoRem x y).1 * y + (QuoRem x y).2 = x ∧
      y < (QuoRem x y).2 ∧ (QuoRem x y).2 ≤ 0 :=
  sorry

example : QuoRem 5 (-2) = (-3, -1) := by decide

end Ch3

end
