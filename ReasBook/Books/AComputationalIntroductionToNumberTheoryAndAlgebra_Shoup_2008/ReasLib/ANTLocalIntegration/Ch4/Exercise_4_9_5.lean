/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.IntRAM
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.Euclid
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Definition_4_9_2

/-! # Exercise 4 9 5: source §§4.7–4.8, decimal/continued-fraction conventions explicit. -/

@[expose] public section

open ANTLocal ANTLocal.IntRAM

namespace ANT.Ch4

/-- The standard, terminating-zero decimal expansion; use |z| and keep the
sign separately for a negative real. This avoids choosing the alternative tail9
expansion at a terminating decimal. -/
noncomputable def decimalDigit (z : ℝ) (i : ℕ) : ℕ :=
  (Int.floor ((10 : ℝ) ^ (i + 1) * |z|) - 10 * Int.floor ((10 : ℝ) ^ i * |z|)).toNat

theorem periodic_decimal_is_rational (z : ℝ) (h : UltimatelyPeriodic (decimalDigit z)) :
    ∃ q : ℚ, (q : ℝ) = z := by sorry

end ANT.Ch4

end
