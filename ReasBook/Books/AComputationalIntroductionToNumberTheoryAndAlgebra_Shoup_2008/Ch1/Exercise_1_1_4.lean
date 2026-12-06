/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.Algebra.Order.Floor
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

public section

/-!
# Exercise 1.1.4: the two-sided floor inequality for `2x`

The source asks: let `x ∈ ℝ`; show that `2⌊x⌋ ≤ ⌊2x⌋ ≤ 2⌊x⌋ + 1`.

These are two independent inequalities, so the item is split into the atomic lower and upper
bounds. The reusable general statements live in `ReasLib.Algebra.Order.Floor`, stated over a
linear ordered ring equipped with a floor, the typeclass context in which the canonical mathlib
floor lemmas `Int.le_floor_add` and `Int.floor_add_intCast` live; the printed `ℝ` case is recorded
as the labeled source-facing specializations below. The proofs are the standard reuse of
`Int.le_floor_add`, `Int.floor_add_intCast`, and `Int.le_floor`, and are left as `sorry` in the
statement stage.
-/

namespace Int

/-- Exercise 1.1.4 (1): for `x ∈ ℝ`, `2 * ⌊x⌋ ≤ ⌊2 * x⌋`. -/
theorem floor_two_mul_lower_real (x : ℝ) : 2 * ⌊x⌋ ≤ ⌊2 * x⌋ :=
  floor_two_mul_lower x

/-- Exercise 1.1.4 (2): for `x ∈ ℝ`, `⌊2 * x⌋ ≤ 2 * ⌊x⌋ + 1`. -/
theorem floor_two_mul_upper_real (x : ℝ) : ⌊2 * x⌋ ≤ 2 * ⌊x⌋ + 1 :=
  floor_two_mul_upper x

end Int

-- Reuse anchors for the canonical floor API supporting Exercise 1.1.4.
#check Int.le_floor_add
#check Int.floor_add_intCast
#check Int.le_floor
#check Int.floor_le_floor
