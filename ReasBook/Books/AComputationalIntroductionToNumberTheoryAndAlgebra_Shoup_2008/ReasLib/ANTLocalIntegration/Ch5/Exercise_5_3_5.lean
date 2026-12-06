/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Exercise_5_1_3_PrimeReciprocalLogSum
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Notation_5_1_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Theorem_5_3_3
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Theorem_5_1_1_Chebyshev

/-!
# Exercise 5.3.5: `∑_{p ≤ x} 1 / log p = π(x) / log x + O(x / (log x)³)`

Source (Shoup, §5.3, heading "Exercise 5.8"): using Chebyshev's theorem and Abel's identity, show
that

`∑_{p ≤ x} 1 / log p = π(x) / log x + O(x / (log x)³)`,

the sum running over primes `p` up to `x`, `π` the prime-counting function, and `O` along `x → ∞`.

Both objects are owned elsewhere and are reused here rather than redefined: the summatory prime
function `∑_{p ≤ x} 1 / log p` is `PrimeReciprocalLogSum.sumPrimeRecipLog`, and `π(x)` is
`Nat.primeCountingReal`. The book's `O(x / (log x)³)` is mathlib's `Asymptotics.IsBigO` toward the
comparison function `fun x ↦ x / (log x)³`, so the identity reads as a bound on the error term
`∑_{p ≤ x} 1 / log p - π(x) / log x`, the canonical `IsBigO` reading of a one-sided `O` estimate.

The named proof inputs, Chebyshev's theorem and Abel's identity, are existing owners rather than
hypotheses: `Nat.primeCountingReal_isBigO_div_log` records Chebyshev's bound for `π`, and
`abel_identity` (Theorem 5.3.3) is the Abel summation identity in step-function form. The
unlabelled `#check` block below records these canonical owners.
-/

@[expose] public section

open Filter
open scoped Asymptotics

namespace PrimeReciprocalLogSum

/-- Exercise 5.3.5 (1): the reciprocal-log prime sum `∑_{p ≤ x} 1 / log p` agrees with
`π(x) / log x` up to an error term of order `x / (log x)³`. In formal terms, using the summatory
prime function `sumPrimeRecipLog` and the real-indexed prime count `Nat.primeCountingReal`, the
difference `∑_{p ≤ x} 1 / log p - π(x) / log x` is `O(x / (log x)³)` along `x → ∞`. -/
theorem sumPrimeRecipLog_isBigO_primeCountingReal_div_log :
    (fun x : ℝ ↦ sumPrimeRecipLog x - (Nat.primeCountingReal x : ℝ) / Real.log x)
      =O[atTop] (fun x : ℝ ↦ x / (Real.log x) ^ 3) :=
  sorry

/-- Exercise 5.3.5 (2): the explicit-constant form of clause (1), namely there is a real
constant `C ≥ 0` with `‖∑_{p ≤ x} 1 / log p - π(x) / log x‖ ≤ C · x / (log x)³` for all sufficiently
large `x`. The bound is stated against the absolute value of the comparison function, so it is
exactly equivalent to the implicit-constant `O` estimate of
`sumPrimeRecipLog_isBigO_primeCountingReal_div_log`. -/
theorem sumPrimeRecipLog_isBigOWith_primeCountingReal_div_log :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ x : ℝ in atTop,
        ‖sumPrimeRecipLog x - (Nat.primeCountingReal x : ℝ) / Real.log x‖
          ≤ C * ‖x / (Real.log x) ^ 3‖ :=
  sorry

end PrimeReciprocalLogSum

-- Reused canonical owners (no label association): the summatory prime function
-- `∑_{p ≤ x} 1 / log p` and the real-indexed prime count `π(x)` come from earlier items;
-- `IsBigO`/`IsBigOWith` are the mathlib owners of the book's `O` notation. The named proof
-- inputs are Chebyshev's theorem `Nat.primeCountingReal_isBigO_div_log` and the Abel identity
-- `abel_identity` of Theorem 5.3.3.
#check PrimeReciprocalLogSum.sumPrimeRecipLog
#check Nat.primeCountingReal
#check Nat.primeCountingReal_isBigO_div_log
#check PrimeReciprocalLogSum.sumPrimeRecipLog_isBigO
#check PrimeReciprocalLogSum.sumPrimeRecipLog_eq_sum_primesLE
#check sum_mul_eq_sub_sub_integral_mul
#check abel_identity
#check Asymptotics.IsBigO
#check Asymptotics.IsBigOWith
