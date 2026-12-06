/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.NumberTheory.ArithmeticFunction.OmegaAsymptotics

/-!
# Exercise 5.1.2: `ω(n) = O(log n / log log n)`

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 126.


This is the source-facing entry. The book's `ω` is the canonical
`ArithmeticFunction.cardDistinctFactors` (with the scoped notation `ω` from
`ArithmeticFunction.omega`) and the book's `O` is mathlib's `Asymptotics.IsBigO`, so the
assertion is owned by the reusable module
`ReasLib.NumberTheory.ArithmeticFunction.OmegaAsymptotics` as
`ArithmeticFunction.cardDistinctFactors_isBigO`, with
`ArithmeticFunction.cardDistinctFactors_isBigOWith` as the explicit-constant companion; the
labelled `#check` block below records those complete expected types.
-/

@[expose] public section

open Filter

open scoped ArithmeticFunction.omega

namespace ArithmeticFunction

/- Exercise 5.1.2: the canonical owners identified by the source. The book's `ω` is mathlib's
`ArithmeticFunction.cardDistinctFactors n`, the number of distinct primes dividing `n`, and the
book's `O` is `Asymptotics.IsBigO` along `atTop` on `ℕ` with comparison function
`fun n ↦ log n / log (log n)`. The bound and its explicit-constant form live in
`ReasLib.NumberTheory.ArithmeticFunction.OmegaAsymptotics`. No alias is introduced here. -/
#check (cardDistinctFactors_isBigO :
    Asymptotics.IsBigO atTop (fun n : ℕ ↦ ((cardDistinctFactors n : ℕ) : ℝ))
      (fun n : ℕ ↦ Real.log n / Real.log (Real.log n)))
#check (cardDistinctFactors_isBigOWith :
    ∃ C : ℝ, 0 < C ∧
      Asymptotics.IsBigOWith C atTop (fun n : ℕ ↦ ((cardDistinctFactors n : ℕ) : ℝ))
        (fun n : ℕ ↦ Real.log n / Real.log (Real.log n)))

end ArithmeticFunction
