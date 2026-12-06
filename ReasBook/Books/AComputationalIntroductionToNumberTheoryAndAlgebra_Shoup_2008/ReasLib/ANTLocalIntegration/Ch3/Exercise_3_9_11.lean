/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.IntRAM
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Sqrt

/-! # Exercise 3 9 11: source §3.5.
Programs, actual executions, binary I/O and all intermediate-size bounds are
explicit in the shared deterministic RAM model. Proof stage may remain sorry. -/

@[expose] public section

open Asymptotics ANTLocal.IntRAM

namespace ANT.Ch3

/-- SourceExercise3.51 asks for an integer-square-root algorithm with the
multiplication-time bound, rather than the slower greedy implementation. -/
theorem fast_integer_square_root (M : ℕ → ℝ) (hM : WellBehaved M)
    (hMul : MultiplicationTimeBound M) :
    ∃ program : Program, ∃ T : ℕ → ℝ, ∃ C d : ℕ, 0 < C ∧ T =O[Filter.atTop] M ∧
      ∀ n : ℕ, 0 < n →
        ComputesWithin program [(n : ℤ)] [(Nat.sqrt n : ℕ)] (T (bitLength n)) C d := by sorry

end ANT.Ch3

end
