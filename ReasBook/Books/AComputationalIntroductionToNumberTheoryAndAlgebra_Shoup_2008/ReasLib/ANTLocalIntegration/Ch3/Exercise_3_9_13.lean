/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.IntRAM
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Sqrt

/-! # Exercise 3 9 13: source §3.5.
Programs, actual executions, binary I/O and all intermediate-size bounds are
explicit in the shared deterministic RAM model. Proof stage may remain sorry. -/

@[expose] public section

open Asymptotics ANTLocal.IntRAM

namespace ANT.Ch3

/-- Actual decimal-array input to binary-power-base output, and the reverse.
The RAM receives digits in the stated source base, never a pre-converted n.
Both direction bounds are O(M(ell)*len(ell)), with the source len(0)=1. -/
theorem fast_base_conversion (w : ℕ) (hw : 0 < w) (M : ℕ → ℝ) (hM : WellBehaved M)
    (hMul : MultiplicationTimeBound M) :
    ∃ toInternal toDecimal : Program, ∃ T : ℕ → ℝ, ∃ C d : ℕ, 0 < C ∧
      T =O[Filter.atTop] (fun ell : ℕ ↦ M ell * (bitLength ell : ℝ)) ∧
      ∀ n : ℕ,
        ComputesRawWithin toInternal (radixVector 10 n) (radixVector (2 ^ w) n)
          (T (bitLength n)) C d ∧
        ComputesRawWithin toDecimal (radixVector (2 ^ w) n) (radixVector 10 n)
          (T (bitLength n)) C d := by sorry


/-- The decimal and internal arrays each include the input integer's sign. -/
theorem fast_signed_base_conversion (w : ℕ) (hw : 0 < w) (M : ℕ → ℝ) (hM : WellBehaved M)
    (hMul : MultiplicationTimeBound M) :
    ∃ toInternal toDecimal : Program, ∃ T : ℕ → ℝ, ∃ C d : ℕ, 0 < C ∧
      T =O[Filter.atTop] (fun ell : ℕ ↦ M ell * (bitLength ell : ℝ)) ∧
      ∀ n : ℤ,
        ComputesRawWithin toInternal (n.sign :: radixVector 10 n.natAbs)
          (n.sign :: radixVector (2 ^ w) n.natAbs) (T (bitLength n)) C d ∧
        ComputesRawWithin toDecimal (n.sign :: radixVector (2 ^ w) n.natAbs)
          (n.sign :: radixVector 10 n.natAbs) (T (bitLength n)) C d := by
  sorry

end ANT.Ch3

end
