/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Int.Lemmas
public import Mathlib.Order.Interval.Set.Basic
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.NumberTheory.EuclideanDivision
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

@[expose] public section
namespace Int

/-- Repeatedly add or subtract a positive divisor until the remainder lies in its interval. -/
def remainderByRepeatedSteps (b a : ℤ) : ℕ → ℤ
  | 0 => a
  | k + 1 =>
      let r := remainderByRepeatedSteps b a k
      if r < 0 then r + b else if b ≤ r then r - b else r

theorem remainderByRepeatedSteps_first_arrival (a b : ℤ) (hb : 0 < b) :
    remainderByRepeatedSteps b a (a / b).natAbs = a % b ∧
      (∀ k < (a / b).natAbs, remainderByRepeatedSteps b a k ∉ Set.Ico 0 b) := by sorry

/-- The quotient and remainder in the book use the floor of the real quotient. -/
theorem floorQuotientRemainder (a b : ℤ) (hb : b ≠ 0) :
    a.fdiv b = ⌊(a : ℝ) / (b : ℝ)⌋ ∧
      a.fmod b = a - b * ⌊(a : ℝ) / (b : ℝ)⌋ := by sorry

theorem floorRemainder_of_pos (a b : ℤ) (hb : 0 < b) : a.fmod b = a % b :=
  Int.fmod_eq_emod_of_nonneg a hb.le
end Int
