/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.IntRAM

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Exercise_3_9_12_SquaringMul

/-!
# Exercise 3.9.12 (= source Exercise 3.52): multiplication from a squaring algorithm

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 88.




The reduction is the difference-of-squares identity `a * b = ((a + b) ^ 2 - (a - b) ^ 2) / 4`,
which computes the product on arbitrary integers from two squarings of
the sum `a + b` and the difference `a - b`, both of length at most `ℓ + 1`, followed by one free
algebraic combination. The source's hypothesis — squaring an `ℓ`-bit integer takes time at most
`S (ℓ)` — is the squared-input owner `SquaredInputOracle` in
`Ch3.Exercise_3_9_12_SquaringMul`: the squaring operation with its value law and the cost law
`squareCost z ≤ S (Int.bitLength z)` at the length of the input. The sum and difference of two
`ℓ`-bit integers have length at most `ℓ + 1` (`sum_bitLength_le`, `sub_bitLength_le`), so the
`S`-units are read at the shifted length `ℓ + 1`. The realizer `productViaSquares`, the concrete
cost `mulFromSquaresCost`, the worst-case cost `mulFromSquaresStepCount`, their companions, and the
`=O[atTop]` bridges live alongside it.

As elsewhere in the chapter, `len a` is the bit length, here `Int.bitLength a` for arbitrary
integers, so "two arbitrary integers of length at most `ℓ`" is the data owner `BoundedInputs ℓ`
(sibling `Ch3.Exercise_3_9_12_SquaringMul`), which stores the two factors together with the two
length proofs `Int.bitLength left ≤ ℓ` and `Int.bitLength right ≤ ℓ`. The assertion "in time
`O (S (ℓ))`" is stated as the pair of the pointwise bound on the reduction's actual cost over
every `x : BoundedInputs ℓ` together with the `=O[atTop]` form of the shifted worst-case cost,
obtained from the pointwise bound `mulFromSquaresCost_boundedInputs_le`
(`mulFromSquaresCost S O a b ≤ mulFromSquaresStepCount S ℓ = 2 * S (ℓ + 1)` for `a`, `b` of bit
length at most `ℓ`) together with the explicit asymptotic shift hypothesis
`hshift : (fun n ↦ S (n + 1)) =O[atTop] S` and `Asymptotics.isBigO_const_mul_self`, which
absorbs the factor `2`. Well-behavedness of `S` alone does not supply `hshift`.
-/

open Asymptotics Filter

public section

open Ch3.Exercise_3_9_12_SquaringMul

namespace Ch3.Exercise_3_9_12_SquaringMul

/-- Exercise 3.9.12 (1) (the reduction computes the product): applying the squared-input squaring
algorithm `O` to the sum `a + b` and the difference `a - b` gives
`(O.square (a + b) - O.square (a - b)) / 4 = a * b` for arbitrary integers `a`, `b`, i.e.
`4 * (a * b) = (a + b) ^ 2 - (a - b) ^ 2`. This is the source's "use this algorithm to compute the
product"; the realizer is `productViaSquares` over the oracle's squaring operation. -/
theorem Exercise_3_9_12_product_via_squares (S : ℕ → ℝ) (O : SquaredInputOracle S) (a b : ℤ) :
    productViaSquares S O a b = a * b :=
  sorry

/-- Exercise 3.9.12 (2) (the running-time clause `O (S (ℓ))`, on inputs of length at most `ℓ`):
for a well-behaved complexity function `S`, a squared-input squaring algorithm `O` (with per-input
cost `O.squareCost` and cost law `O.squareCost z ≤ S (Int.bitLength z)`), the side condition
`S 0 ≤ S 1`, and the explicit asymptotic shift hypothesis
`hshift : (fun n ↦ S (n + 1)) =O[atTop] S`, the reduction computes the product of two integers of
length at most `ℓ` in time `O (S (ℓ))`. Concretely, both `(A)` the reduction's actual cost
`mulFromSquaresCost S O x.left x.right`, i.e.
`O.squareCost (x.left + x.right) + O.squareCost (x.left - x.right)`, on every
`x : BoundedInputs ℓ` is at most the shifted worst-case bound
`mulFromSquaresStepCount S ℓ = 2 * S (ℓ + 1)` (the sum and difference live at length at most
`ℓ + 1`), and `(B)` the shifted worst-case cost function `ℓ ↦ mulFromSquaresStepCount S ℓ` is
`=O[atTop] S`. The shift is not derivable from well-behavedness, so `hshift` is an explicit
hypothesis. -/
theorem Exercise_3_9_12_mul_in_bigO (S : ℕ → ℝ) (O : SquaredInputOracle S)
    (hS : WellBehavedComplexity.WellBehaved S) (hS0 : S 0 ≤ S 1)
    (hshift : (fun n : ℕ ↦ S (n + 1)) =O[atTop] S) :
    (∀ ℓ : ℕ, ∀ x : BoundedInputs ℓ,
        mulFromSquaresCost S O x.left x.right ≤ mulFromSquaresStepCount S ℓ) ∧
      (fun ℓ : ℕ ↦ mulFromSquaresStepCount S ℓ) =O[atTop] S :=
  sorry

-- The oracle-cost bound and the `=O` estimate are also available atomically:
#check mulFromSquaresCost_boundedInputs_le
#check mulFromSquaresStepCount_isBigO

-- Canonical anchors for this item: the squared-input squaring-oracle owner, its constructor and
-- value and cost projections, the deterministic reduction realizer and cost data, and the
-- estimate in `=O[atTop]` form.
#check SquaredInputOracle
#check SquaredInputOracle.ofData
#check SquaredInputOracle.square_eq_mul
#check sum_bitLength_le
#check sub_bitLength_le
#check SquaredInputOracle.squareCost_le
open Ch3.Exercise_3_9_12_SquaringMul in
#check productViaSquares
open Ch3.Exercise_3_9_12_SquaringMul in
#check productViaSquares_eq_mul
open Ch3.Exercise_3_9_12_SquaringMul in
#check mulFromSquaresCost
open Ch3.Exercise_3_9_12_SquaringMul in
#check mulFromSquaresStepCount
open Ch3.Exercise_3_9_12_SquaringMul in
#check mulFromSquaresCost_le
open Ch3.Exercise_3_9_12_SquaringMul in
#check mulFromSquaresCost_boundedInputs_le
#check BoundedInputs
#check BoundedInputs.ofData
open Ch3.Exercise_3_9_12_SquaringMul in
#check mulFromSquaresStepCount_isBigO
open Ch3.Exercise_3_9_12_SquaringMul in
#check mulFromSquaresComposedCost_isBigO
#check WellBehavedComplexity.WellBehaved
#check Int.bitLength


/-- Convert an actual integer-squaring algorithm into an actual multiplication
algorithm using the source's well-behaved cost condition. -/
theorem multiplication_via_RAM_squaring (S : ℕ → ℝ) (hS : ANTLocal.IntRAM.WellBehaved S)
    (hSquare : ∃ square : ANTLocal.IntRAM.Program, ∃ C d : ℕ, 0 < C ∧
      ∀ a : ℤ, ANTLocal.IntRAM.ComputesWithin square [a] [a ^ 2]
        (S (ANTLocal.IntRAM.bitLength a)) C d) :
    ∃ multiply : ANTLocal.IntRAM.Program, ∃ T : ℕ → ℝ, ∃ C d : ℕ,
      0 < C ∧ T =O[atTop] S ∧
      ∀ (ℓ : ℕ) (a b : ℤ), ANTLocal.IntRAM.bitLength a ≤ ℓ →
        ANTLocal.IntRAM.bitLength b ≤ ℓ →
        ANTLocal.IntRAM.ComputesWithin multiply [a, b] [a * b] (T ℓ) C d := by
  sorry

end Exercise_3_9_12_SquaringMul

end Ch3
