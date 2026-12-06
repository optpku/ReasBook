/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Definition_5_1_1

/-!
# Example 5.1.1: concrete values of the real-indexed prime counter

Shoup, §5.1, Example 5.1.1 records the numerical values `π(1) = 0`, `π(2) = 1`, and
`π(7.5) = 4` of the real-indexed prime-counting function `Nat.primeCountingReal` (owner:
`Ch5/Notation_5_1_1.lean`, whose canonical value companions `Nat.primeCountingReal_one`,
`Nat.primeCountingReal_two`, and `Nat.primeCountingReal_seven_point_five` live in
`Ch5/Definition_5_1_1.lean`).

This module isolates the source's three concrete example clauses under one source-facing name so
that later §5.1 items can import them cheaply without pulling the full item file. The source-facing
entry `Nat.primeCountingReal_example_5_1_1` re-exports the three existing canonical value facts by
applying them; the companion theorems `..._one`, `..._two`, and `..._seven_point_five` restate each
clause separately. No new mathematical owner is introduced: `π` remains `Nat.primeCountingReal`,
and every proof body is `:= sorry` in this stage.
-/

namespace Nat

@[expose] public section

/-- Example 5.1.1: the source's concrete values `π(1) = 0`, `π(2) = 1`, and `π(7.5) = 4` of the
real-indexed prime-counting function `Nat.primeCountingReal x = Nat.primeCounting ⌊x⌋₊`, packaged
as the ordered triple the source lists. The non-integer argument `7.5` is preserved; the three
clauses are also available separately as `primeCountingReal_example_5_1_1_one`,
`primeCountingReal_example_5_1_1_two`, and `primeCountingReal_example_5_1_1_seven_point_five`,
and the values are re-exports of the canonical owners `primeCountingReal_one`,
`primeCountingReal_two`, and `primeCountingReal_seven_point_five` of Definition 5.1.1. -/
theorem primeCountingReal_example_5_1_1 :
    primeCountingReal 1 = 0 ∧ primeCountingReal 2 = 1 ∧ primeCountingReal (7.5 : ℝ) = 4 :=
  sorry

/-- Example 5.1.1 (1): the source's first value `π(1) = 0`, the same fact owned canonically as
`Nat.primeCountingReal_one`. -/
theorem primeCountingReal_example_5_1_1_one : primeCountingReal 1 = 0 :=
  sorry

/-- Example 5.1.1 (2): the source's second value `π(2) = 1`, the same fact owned canonically as
`Nat.primeCountingReal_two`. -/
theorem primeCountingReal_example_5_1_1_two : primeCountingReal 2 = 1 :=
  sorry

/-- Example 5.1.1 (3): the source's third value `π(7.5) = 4`, exhibiting the real-argument
convention `π(x) = π(⌊x⌋₊)` at a non-integer input. This is the same fact owned canonically as
`Nat.primeCountingReal_seven_point_five`. -/
theorem primeCountingReal_example_5_1_1_seven_point_five : primeCountingReal (7.5 : ℝ) = 4 :=
  sorry

end

end Nat
