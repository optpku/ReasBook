/-
Authors: Yankun Wang
-/

module

public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

/-!
# Exercise 2.11.5 (source Exercise 2.51): the Mangoldt function and its divisor sums

Source (Shoup, Exercise 2.51, §2.9 "Summations over divisors"): the *Mangoldt function* `Λ` is
defined for every positive integer `n` by

  `Λ n = log p`, if `n = p ^ k` for some prime `p` and positive integer `k`,
  `Λ n = 0`, otherwise;

the exercise asks to show the divisor-sum identity

  `∑_{d ∣ n} Λ d = log n`,

and to deduce from it the Möbius-weighted identity

  `Λ n = - ∑_{d ∣ n} μ(d) log d`.

Translation dictionary used below: an arithmetic function is `ArithmeticFunction ℝ` (a function
`ℕ → ℝ` vanishing at `0`), the Mangoldt function is
`ArithmeticFunction.vonMangoldt : ArithmeticFunction ℝ`,
"`n = p ^ k` for a prime `p` and `k > 0`" is `IsPrimePow n`, the prime `p` is `Nat.minFac n`, the
logarithm is `Real.log`, "`d ∣ n`" ranges over `n.divisors`, and the Möbius function is
`ArithmeticFunction.moebius` coerced to `ℝ`.

Every object and both identities are already owned verbatim by mathlib: the defining formula by
`ArithmeticFunction.vonMangoldt` / `ArithmeticFunction.vonMangoldt_apply`, the first identity by
`ArithmeticFunction.vonMangoldt_sum`, and the deduced second identity by
`ArithmeticFunction.sum_moebius_mul_log_eq`. The labelled entries below are therefore thin,
source-faithful bridges to those canonical owners rather than new owners. The deduced step is
Möbius inversion; its reusable tool form is the sibling item
`Ch2/Remark_2_11_5.lean` (`ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq`), not restated here.
The Dirichlet-product packaging of the same facts (`Λ * ζ = log`, `μ * log = Λ`) is
available as
`ArithmeticFunction.vonMangoldt_mul_zeta` / `ArithmeticFunction.moebius_mul_log_eq_vonMangoldt`.
-/

public section

open ArithmeticFunction
open scoped ArithmeticFunction ArithmeticFunction.Moebius

/-
Exercise 2.11.5 (1): the Mangoldt function `Λ` is defined on positive integers by
`Λ n = log p` when `n = p ^ k` for a prime `p` and positive integer `k`, and `Λ n = 0` otherwise.
This is the canonical owner `ArithmeticFunction.vonMangoldt`, whose defining equation is recorded by
`ArithmeticFunction.vonMangoldt_apply` (`Λ n = if IsPrimePow n then Real.log (minFac n) else 0`),
with `IsPrimePow n` being the source's "`n = p ^ k`" and `Nat.minFac n` the prime `p`.
-/
#check ArithmeticFunction.vonMangoldt
#check ArithmeticFunction.vonMangoldt_apply

/-
Exercise 2.11.5 (2): the identity `∑_{d ∣ n} Λ d = log n`. The sum runs over the divisors `d`
of `n` and `Λ` is the Mangoldt function; this is the canonical owner
`ArithmeticFunction.vonMangoldt_sum`. The source's "positive integers `n`" is the standard
`n.divisors` convention, which makes the identity hold for every `n : ℕ`.
-/
#check ArithmeticFunction.vonMangoldt_sum

/-
Exercise 2.11.5 (3): the deduced identity `Λ n = - ∑_{d ∣ n} μ(d) log d`, i.e.
`∑_{d ∣ n} μ(d) log d = - Λ n`. This is the canonical owner
`ArithmeticFunction.sum_moebius_mul_log_eq`, with `μ` the Möbius function coerced to `ℝ` and
`Real.log` the logarithm.
-/
#check ArithmeticFunction.sum_moebius_mul_log_eq
