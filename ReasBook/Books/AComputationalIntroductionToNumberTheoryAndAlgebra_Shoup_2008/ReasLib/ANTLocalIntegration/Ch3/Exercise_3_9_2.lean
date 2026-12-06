/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.IntRAM
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Sqrt

/-! # Exercise 3 9 2: source §3.5.
Programs, actual executions, binary I/O and all intermediate-size bounds are
explicit in the shared deterministic RAM model. Proof stage may remain sorry. -/

@[expose] public section

open Asymptotics ANTLocal.IntRAM

namespace ANT.Ch3

/-- The historical RAM assertion in this source paragraph. The RAM's
polynomial intermediate-word bound is included in ComputesWithin. -/
theorem linear_ram_multiplication :
    ∃ program : Program, ∃ T : ℕ → ℝ, ∃ C d : ℕ, 0 < C ∧
      T =O[Filter.atTop] (fun ell : ℕ ↦ (ell : ℝ)) ∧
      ∀ ell a b : ℕ, 0 < ell → 0 < a → 0 < b →
        bitLength (a : ℤ) ≤ ell → bitLength (b : ℤ) ≤ ell →
        ComputesWithin program [(a : ℤ), (b : ℤ)] [(a * b : ℕ)] (T ell) C d := by sorry

end ANT.Ch3

end
