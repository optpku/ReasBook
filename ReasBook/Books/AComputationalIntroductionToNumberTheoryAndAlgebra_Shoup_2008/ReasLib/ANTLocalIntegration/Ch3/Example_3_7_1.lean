/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.IntRAM
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Sqrt

/-! # Example 3 7 1: source-faithful executable data and precise contracts. -/

@[expose] public section

open ANTLocal.IntRAM

namespace ANT.Ch3

/-- The integer's sign, cached bit length and a specified valid bit are
read in O(1) RAM instructions. A bit query uses a word index stored before the
sign/length/digits data; the complete integer is not a machine word. -/
theorem constant_time_metadata_queries :
    ∃ signProgram lengthProgram bitProgram : Program, ∃ K : ℝ, 0 < K ∧
      ∃ C d : ℕ, 0 < C ∧ ∀ a : ℤ,
      ComputesRawWithin signProgram (serialize [a]) [if a = 0 then 0 else if a < 0 then -1 else 1] K C d ∧
      ComputesRawWithin lengthProgram (serialize [a]) [(bitLength a : ℤ)] K C d ∧
      (∀ i : ℕ, i < bitLength a →
        ComputesRawWithin bitProgram ((i : ℤ) :: serialize [a])
          [((binaryDigits a.natAbs).getD i 0 : ℤ)] K C d) := by sorry

/-- Powers-of-two multiplication and floor division have linear bit-RAM
implementations. The input word for a shift may be binary-encoded; the bound
includes reading it and the input/output lengths. -/
theorem binary_shifts_linear :
    ∃ left right : Program, ∃ K : ℝ, 0 < K ∧ ∃ C d : ℕ, 0 < C ∧
      ∀ a : ℤ, ∀ s : ℕ,
        ComputesWithin left [a, (s : ℤ)] [a * 2 ^ s]
          (K * (bitLength a + bitLength s + bitLength (a * 2 ^ s) : ℕ)) C d ∧
        ComputesWithin right [a, (s : ℤ)] [a / 2 ^ s]
          (K * (bitLength a + bitLength s : ℕ)) C d := by sorry

theorem binary_internal_conversion_linear (w : ℕ) (hw : 0 < w) :
    ∃ toBinary fromBinary : Program, ∃ K : ℝ, 0 < K ∧ ∃ C d : ℕ, 0 < C ∧ ∀ n : ℕ,
      ComputesRawWithin toBinary (radixVector (2 ^ w) n) (radixVector 2 n)
        (K * (bitLength n : ℝ)) C d ∧
      ComputesRawWithin fromBinary (radixVector 2 n) (radixVector (2 ^ w) n)
        (K * (bitLength n : ℝ)) C d := by sorry

end ANT.Ch3

end
