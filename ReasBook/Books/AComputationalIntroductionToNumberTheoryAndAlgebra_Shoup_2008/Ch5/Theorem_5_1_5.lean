/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Proposition_5_1_2_Theta
public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.NumberTheory.Chebyshev

/-!
# Theorem 5.1.5: `ϑ(x) = Θ(x)`

Source (Shoup, §5.1, Theorem 5.7, labelled `Theorem 5.1.5` here): Chebyshev's theta function
`ϑ(x) = ∑_{p ≤ x} log p` satisfies `ϑ(x) = Θ(x)`, i.e. `ϑ` is bounded above and below by constant
multiples of `x` for all large `x`.

Both objects are canonical: `ϑ` is mathlib's `Chebyshev.theta` (owner recorded in
`Ch5.Definition_5_1_4`) and the two-sided `Θ` is mathlib's `Asymptotics.IsTheta` along `atTop`.
The exact assertion `Chebyshev.theta =Θ[atTop] (fun x : ℝ ↦ x)` is already owned by
`Chebyshev.theta_isTheta_self` in `Ch5.Proposition_5_1_2_Theta`; this item is pure canonical reuse,
so the labeled entry below is a check-only block rather than a duplicate public theorem.
-/

@[expose] public section

open Filter

open scoped Asymptotics

/-
Theorem 5.1.5: `ϑ(x) = Θ(x)`, i.e. `Chebyshev.theta =Θ[atTop] (fun x : ℝ ↦ x)`.
Canonical reuse of `Chebyshev.theta_isTheta_self`; the defining sum `ϑ x = ∑_{p ≤ x} log p`
with `p` ranging over primes is the primality-filtered view `Chebyshev.theta_eq_sum_primesLE`.
-/
#check Chebyshev.theta_isTheta_self
#check Chebyshev.theta_eq_sum_primesLE
