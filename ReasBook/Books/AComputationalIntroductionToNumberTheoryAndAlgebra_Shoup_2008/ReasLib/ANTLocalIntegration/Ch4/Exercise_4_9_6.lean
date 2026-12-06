/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.IntRAM
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.Euclid
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Exercise_4_9_5

/-! # Exercise 4 9 6: source §§4.7–4.8, decimal/continued-fraction conventions explicit. -/

@[expose] public section

open ANTLocal ANTLocal.IntRAM

namespace ANT.Ch4

theorem rational_decimal_residue_collision (s t : ℕ) (ht : 0 < t) (hs : s < t)
    (hcop : Nat.Coprime s t) :
    ∃ k k' : ℕ, k < k' ∧ Nat.ModEq t (s * 10 ^ k) (s * 10 ^ k') := by sorry

theorem rational_decimal_period_iff (s t : ℕ) (ht : 0 < t) (hs : s < t)
    (hcop : Nat.Coprime s t) (k k' : ℕ) (hk : k < k') :
    PeriodicFrom (decimalDigit ((s : ℝ) / t)) k (k' - k) ↔
      Nat.ModEq t (s * 10 ^ k) (s * 10 ^ k') := by sorry

theorem rational_decimal_coprime_period (s t : ℕ) (ht : 0 < t) (hs : s < t)
    (hcop : Nat.Coprime s t) (h10 : Nat.Coprime 10 t) :
    PurelyPeriodic (decimalDigit ((s : ℝ) / t)) ∧
      sequencePeriod (decimalDigit ((s : ℝ) / t)) = orderOf (10 : ZMod t) := by sorry

/-- A least stripping index exists, so part(d) is not conditional on an
unestablished existence assumption. -/
theorem base10_stripping_index_exists (t : ℕ) (ht : 0 < t) :
    ∃ k : ℕ, Nat.Coprime 10 (t / Nat.gcd (10 ^ k) t) := by sorry

theorem rational_decimal_general_period (s t : ℕ) (ht : 0 < t) (hs : s < t)
    (hcop : Nat.Coprime s t) (k : ℕ)
    (hk : Nat.Coprime 10 (t / Nat.gcd (10 ^ k) t))
    (hkmin : ∀ j : ℕ, j < k → ¬ Nat.Coprime 10 (t / Nat.gcd (10 ^ j) t)) :
    UltimatelyPeriodic (decimalDigit ((s : ℝ) / t)) ∧
      sequencePreperiod (decimalDigit ((s : ℝ) / t)) = k ∧
      sequencePeriod (decimalDigit ((s : ℝ) / t)) =
        orderOf (10 : ZMod (t / Nat.gcd (10 ^ k) t)) := by sorry

end ANT.Ch4

end
