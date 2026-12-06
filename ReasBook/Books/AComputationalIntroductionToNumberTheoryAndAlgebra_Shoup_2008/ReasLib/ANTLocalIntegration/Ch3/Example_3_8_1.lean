/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.ZMod.Basic

/-! Shoup, Example 3.5. The binary digits of 37 are processed from left to right. -/

@[expose] public section

namespace Ch3

/-- All running values, starting with the initial value of β. -/
def repeatedSquaringTrace37 {n : ℕ} (a : ZMod n) : List (ZMod n) :=
  [true, false, false, true, false, true].scanl
    (fun b bit ↦ if bit then b * b * a else b * b) 1

/-- The computed exponents are the successive binary prefixes, including the initial zero. -/
theorem repeatedSquaringTrace37_eq {n : ℕ} (a : ZMod n) :
    repeatedSquaringTrace37 a = [1, a, a ^ 2, a ^ 4, a ^ 9, a ^ 18, a ^ 37] := by
  simp [repeatedSquaringTrace37, pow_succ, mul_assoc]

end Ch3
