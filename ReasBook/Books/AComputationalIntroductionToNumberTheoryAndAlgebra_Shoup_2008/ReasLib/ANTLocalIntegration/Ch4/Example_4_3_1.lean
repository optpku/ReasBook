/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.IntRAM
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.Euclid
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Data.List.OfFn
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Theorem_4_3_1

/-! # Example 4 3 1: faithful source §§4.3/4.5; actual encoded RAM executions for runtime claims. -/

@[expose] public section

open ANTLocal ANTLocal.IntRAM

namespace ANT.Ch4

def solveLinearCongruence (n a b : ℕ) : Option ℤ :=
  let d := Nat.gcd a n
  if d ∣ b then some ((inverseMod (n / d) (a / d) * (b / d : ℕ)) % (n / d : ℕ))
  else none

theorem linear_congruence_algorithm_correct (n a b : ℕ) (hn : 0 < n)
    (ha : a < n) (hb : b < n) :
    (solveLinearCongruence n a b = none ↔ ¬ ∃ z : ℤ, Int.ModEq n ((a : ℤ) * z) b) ∧
    (∀ z : ℤ, solveLinearCongruence n a b = some z →
      0 ≤ z ∧ z < n / Nat.gcd a n ∧ Int.ModEq n ((a : ℤ) * z) b) := by sorry

theorem linear_congruence_running_time :
    ∃ program : Program, ∃ K : ℝ, 0 < K ∧ ∃ C d : ℕ, 0 < C ∧ ∀ n a b : ℕ,
      0 < n → a < n → b < n →
        ComputesWithin program [(n : ℤ), (a : ℤ), (b : ℤ)]
          (match solveLinearCongruence n a b with | none => [0] | some z => [1, z])
          (K * (bitLength n : ℝ) ^ 2) C d := by sorry

end ANT.Ch4

end
