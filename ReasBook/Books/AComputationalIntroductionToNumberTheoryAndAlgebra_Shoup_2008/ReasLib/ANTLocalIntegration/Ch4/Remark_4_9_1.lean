/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Conjecture_4_9_1

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.IntRAM
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.Euclid
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Exercise_4_9_5

/-! # Remark 4 9 1: source §§4.7–4.8, decimal/continued-fraction conventions explicit. -/

@[expose] public section

open ANTLocal ANTLocal.IntRAM

namespace ANT.Ch4

/-- The specific consequence of Artin's conjecture needed by the source;
this conjectural hypothesis is not asserted as a theorem. -/
def ArtinBaseTen : Prop := Set.Infinite {p : ℕ | Nat.Prime p ∧ orderOf (10 : ZMod p) = p - 1}

theorem artin_implies_infinitely_many_full_repetends (hArtin : ArtinBaseTen) :
    Set.Infinite {t : ℕ | Nat.Prime t ∧ ∀ s : ℕ, 0 < s → s < t →
      PurelyPeriodic (decimalDigit ((s : ℝ) / t)) ∧
      sequencePeriod (decimalDigit ((s : ℝ) / t)) = t - 1} := by sorry


/-- Instantiate the book's Artin conjecture at base ten. -/
theorem artin_base_ten_of_conjecture (h : ArithmeticProgression.artinsConjecture) : ArtinBaseTen := by
  sorry

end ANT.Ch4

end
