/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Notation_5_1_1
public import Mathlib.NumberTheory.Chebyshev

/-!
# Exercise 5.3.4: a sharper Chebyshev estimate

Source (Shoup, §5.3, labelled `EXERCISE 5.7`): using Chebyshev's theorem and Abel's identity,
prove the stronger form of Theorem 5.5 (item `Theorem 5.1.3`), namely
`ϑ(x) = π(x) log x + O(x / log x)` as `x → ∞`.

Here `ϑ` is mathlib's `Chebyshev.theta` and `π` is the chapter's real-indexed prime count
`Nat.primeCountingReal`. The source equation is stated directly as the asymptotic relation for
the difference `π(x) log x - ϑ(x)`.
-/

@[expose] public section

open Filter Real

open scoped Asymptotics

namespace Nat

/-- Exercise 5.3.4 (Shoup, `EXERCISE 5.7`): the stronger form of Theorem 5.5,
`ϑ(x) = π(x) log x + O(x / log x)`, i.e.
`π(x) log x - ϑ(x) = O(x / log x)` as `x → ∞`. -/
theorem primeCountingReal_mul_log_sub_theta_isBigO :
    Asymptotics.IsBigO atTop
      (fun x : ℝ ↦ (primeCountingReal x : ℝ) * Real.log x - Chebyshev.theta x)
      (fun x : ℝ ↦ x / Real.log x) :=
  sorry

end Nat

end
