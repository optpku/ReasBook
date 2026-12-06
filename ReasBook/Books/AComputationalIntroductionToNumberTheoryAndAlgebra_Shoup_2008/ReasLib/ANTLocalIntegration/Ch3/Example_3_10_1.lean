/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.IntRAM

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Example_3_10_1_LenWidthDigitCost

/-!
# Example 3.10.1: the RAM versus the circuit model of computation

The source's §3.6 "Notes" passage compares the RAM and circuit models in prose: the RAM models
computers as we know them, while its formally defined version allows one to "cheat" by storing
`O(len ℓ)`-bit integers in a single cell. The single quantitative claim is that, for an operand of
bit length `ℓ`, one may choose the base `B` to have `len ℓ` bits, in which case the §3.3
quadratic-time integer algorithms would take time `O((ℓ / len ℓ) ^ 2)`. The book then fixes `B` as
a formal asymptotic constant.

Here `ℓ` denotes the operand bit length, `len ℓ` its bit length as a number of bits of `B`, and
`Ch3.lenWidthDigitCost ℓ w` is the quadratic digit-cost scale of the §3.3 algorithms on an
`ℓ`-bit operand with a base of bit length `w`. The source's regime is the instantiation
`w = Nat.size ℓ`.

RAM/circuit comparison and the discussion of memory realism are explanatory prose only and are not
formalized as claims.
-/
public section

namespace Ch3

/-- Example 3.10.1: for an `ℓ`-bit operand and base `B` of `len ℓ` bits, the §3.3 quadratic
algorithms have the square of the rounded-up digit count as their cost scale. -/
theorem ram_lenWidth_quadraticCost (ℓ : ℕ) :
    lenWidthDigitCost ℓ (Nat.size ℓ) = ((ℓ + (Nat.size ℓ - 1)) / Nat.size ℓ) ^ 2 := rfl


open Asymptotics in
/-- A word width of len(ell) gives the stated improved quadratic digit cost. -/
theorem ram_logarithmic_width_quadratic_bound :
    (fun ℓ : ℕ ↦ (lenWidthDigitCost ℓ (ANTLocal.IntRAM.bitLength ℓ) : ℝ)) =O[Filter.atTop]
      (fun ℓ : ℕ ↦ ((ℓ : ℝ) / (ANTLocal.IntRAM.bitLength ℓ : ℝ)) ^ 2) := by
  sorry

end Ch3

end
