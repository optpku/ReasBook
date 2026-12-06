/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Exercise_5_3_7_AsymptoticRigidity
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Example_5_10_1

/-!
# Exercise 5.3.7: the constant in `π(x) ∼ c · x / log x` must be `1`

Shoup, *A Computational Introduction to Number Theory and Algebra*, §5.3 ("Mertens' theorem"),
source Exercise 5.10 (item label `Exercise 5.3.7`): show that if `π(x) ∼ c x / log x` for some
constant `c`, then we must have `c = 1`. The item label is preserved verbatim even though the source
numbers the exercise 5.10.

The source's `π(x)` is the chapter's real-indexed prime count `Nat.primeCountingReal`, its
`x / log x` is `Nat.expectedPrimeCount`, and its `∼` is mathlib's `Asymptotics.IsEquivalent` with
the scoped notation `~[atTop]` (`Ch5.Notation_5_1_1`). The source's "some constant `c`" is an
explicit real parameter `c : ℝ`.

The mathematical content is the reusable rigidity theorem
`Nat.IsEquivalent_primeCountingReal` of
`Ch5.Exercise_5_3_7_AsymptoticRigidity`: it needs only Chebyshev's theorem, and the source does not
hypothesize that `π(x)/(x/log x)` converges (that is a later exercise). The main labeled entry below
is a thin source-facing restatement; the prime number theorem item (`Ch5.Example_5_10_1`) is the
consistency side showing that the value `c = 1` is realized. The theorem is one-directional: the
converse (`c = 1` implying `π ∼ c · x / log x`) is the prime number theorem and is *not* claimed
here for arbitrary `c` (it is false: for `c = 2` the two sides are both zero on `(0, 1)` but have
different asymptotic ratios). The proof body is `:= sorry` in this stage.

## Canonical owners reused

-- The asymptotic vocabulary is mathlib's `Asymptotics.IsEquivalent`, the prime count and target are
-- owned by `Ch5.Notation_5_1_1` and `Ch5.Example_5_10_1`, and Chebyshev's theorem is the Θ owner.
#check Asymptotics.IsEquivalent
#check Nat.primeCountingReal
#check Nat.expectedPrimeCount
#check Nat.primeCountingReal_isTheta_div_log
#check Nat.primeCountingReal_isEquivalent
-/

@[expose] public section

open Filter
open scoped Asymptotics Topology

namespace Nat

/-- Exercise 5.3.7 (Shoup Exercise 5.10): if `π(x) ∼ c x / log x` for a real constant `c`, then
`c = 1`. Here `π` is `Nat.primeCountingReal` and `x / log x` is `Nat.expectedPrimeCount`, so the
hypothesis is the asymptotic equivalence `π ∼[atTop] (fun x ↦ c * expectedPrimeCount x)`. -/
theorem primeCountingReal_eq_one_of_isEquivalent (c : ℝ)
    (hc : (fun x : ℝ ↦ (primeCountingReal x : ℝ)) ~[atTop]
      (fun x : ℝ ↦ c * expectedPrimeCount x)) :
    c = 1 :=
  IsEquivalent_primeCountingReal c hc

end Nat
