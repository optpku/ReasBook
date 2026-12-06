/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Theorem_5_1_1_Chebyshev

/-!
# Theorem 5.1.1: Chebyshev's theorem, `π(x) = Θ(x / log x)`

Source (Shoup, §5.1, Theorem 5.1, Chebyshev's theorem): the prime-counting function `π(x)`,
the number of primes up to and including the real number `x ≥ 0`, satisfies
`π(x) = Θ(x / log x)`, where `Θ` is the two-sided asymptotic order of §3.1 as `x → ∞`.

The book's `π(x)` is the chapter's canonical real-indexed prime count `Nat.primeCountingReal`
and the book's `Θ` is mathlib's `Asymptotics.IsTheta`, so the assertion is owned by the reusable
foundation module `Ch5.Theorem_5_1_1_Chebyshev` as `Nat.primeCountingReal_isTheta_div_log`.
Following the chapter's sibling precedent (as in `Ch5.Exercise_5_1_3`), this source-facing file
restates the labelled `Nat` claim flat over the book's real index `x` and right-hand side
`x / log x`, together with the two one-sided order halves.
-/

@[expose] public section

open Filter

open scoped Asymptotics

namespace Nat

/-- Theorem 5.1.1: Chebyshev's theorem, `π(x) = Θ(x / log x)`. The book's `π(x)` is the chapter's
canonical real-indexed prime count `primeCountingReal`, the number of primes up to and including
the real `x ≥ 0`, and the book's `Θ` is the two-sided asymptotic order of §3.1, so this reads as
`(fun x : ℝ ↦ (primeCountingReal x : ℝ)) =Θ[atTop] (fun x : ℝ ↦ x / log x)` as `x → ∞`. It is the
source-facing restatement of the reusable foundation `Nat.primeCountingReal_isTheta_div_log`. -/
theorem primeCountingReal_isTheta_source :
    Asymptotics.IsTheta atTop (fun x : ℝ ↦ (primeCountingReal x : ℝ))
      (fun x : ℝ ↦ x / Real.log x) := primeCountingReal_isTheta_div_log

/-- Theorem 5.1.1, upper-order half: the prime count is `O(x / log x)`, i.e.
`π(x) ≤ C · x / log x` for some constant `C ≥ 0` and all sufficiently large `x`. It is the
source-facing restatement of `Nat.primeCountingReal_isBigO_div_log`. -/
theorem primeCountingReal_isBigO_source :
    Asymptotics.IsBigO atTop (fun x : ℝ ↦ (primeCountingReal x : ℝ))
      (fun x : ℝ ↦ x / Real.log x) := primeCountingReal_isBigO_div_log

/-- Theorem 5.1.1, lower-order half: `x / log x` is `O(π(x))`, the direction asserting that the
prime count is not asymptotically smaller than `x / log x`. It is the source-facing restatement of
`Nat.primeCountingReal_isBigO_of_div_log`. -/
theorem primeCountingReal_isBigO_of_div_log_source :
    Asymptotics.IsBigO atTop (fun x : ℝ ↦ x / Real.log x)
      (fun x : ℝ ↦ (primeCountingReal x : ℝ)) := primeCountingReal_isBigO_of_div_log

-- Theorem 5.1.1, explicit-constant view: `π(x) ≤ C · x / log x` eventually, for some positive real
-- constant `C`. The canonical owner is `Asymptotics.IsBigOWith`; the statement is
-- `Nat.primeCountingReal_le_const_mul_div_log` in the foundation module.
#check Nat.primeCountingReal_le_const_mul_div_log

end Nat
