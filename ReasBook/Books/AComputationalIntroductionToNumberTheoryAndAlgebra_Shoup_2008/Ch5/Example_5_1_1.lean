/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Example_5_1_1_PrimeCountingValues

/-!
# Example 5.1.1: concrete values of the prime-counting function `π(x)`

Source (Shoup, §5.1, Example 5.1.1, immediately after the definition of `π(x)` for real `x ≥ 0`):
`π(1) = 0`, `π(2) = 1`, and `π(7.5) = 4`. This is a purely numerical illustration of the
real-indexed prime counter `Nat.primeCountingReal x = Nat.primeCounting ⌊x⌋₊`, whose owner is
`Ch5/Notation_5_1_1.lean`.

The three concrete source values already exist as the named value companions of Definition 5.1.1
(`Nat.primeCountingReal_one`, `Nat.primeCountingReal_two`,
`Nat.primeCountingReal_seven_point_five`), so this item must not redeclare duplicates under those
names. The source's exact three clauses are therefore isolated here under the single source-facing
name `Nat.primeCountingReal_example_5_1_1` (see `Ch5/Example_5_1_1_PrimeCountingValues.lean`),
each clause a separate `theorem ... := sorry` body, while the canonical owners are recorded in the
labelled `#check` block below. The non-integer argument `7.5` is preserved verbatim.
-/

-- Example 5.1.1: the source's concrete values `π(1) = 0`, `π(2) = 1`, and `π(7.5) = 4` are
-- re-exported in full by the source-facing declaration `Nat.primeCountingReal_example_5_1_1`,
-- with the individual canonical value owners recorded below.
#check Nat.primeCountingReal
#check Nat.primeCountingReal_one
#check Nat.primeCountingReal_two
#check Nat.primeCountingReal_seven_point_five
#check Nat.primeCountingReal_example_5_1_1
