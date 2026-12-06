/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.CharP.Lemmas
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.Algebra.CharP.IntegralDomain

/-!
# Theorem 7.2.3: the characteristic of an integral domain is zero or a prime

Shoup, §7.1.2 (Zero divisors and integral domains). The passage is rendered in the source prose as
"Theorem 7.5"; the authoritative label for this item is `Theorem 7.2.3`:

> The characteristic of an integral domain is either zero or a prime.

The source-faithful proof-only dichotomy is owned by `CharP.ringChar_eq_zero_or_prime` in the
reusable module `ReasLib/Algebra/CharP/IntegralDomain.lean`. The canonical mathlib owners of the
same mathematics are `CharP.char_is_prime_or_zero`, `CharP.exists'`, and
`CharP.ringChar_zero_iff_CharZero`, checked below for provenance.

An integral domain is a commutative ring with `IsDomain R` (nontrivial, no zero divisors). Its
characteristic is the canonical `ringChar R` (the additive order of `1`); "characteristic zero" is
`ringChar R = 0`, equivalently `CharZero R`. The proof mechanism recorded by the source is *not*
restated as a hypothesis: a domain is not the trivial ring, so `m ≠ 1`, and a composite `m = s * t`
with `1 < s, t < m` yields `(s · 1) (t · 1) = 0` with both factors non-zero, contradicting the
absence of zero divisors.
-/

public section

universe u

/- Theorem 7.2.3. The characteristic of an integral domain is either zero or a prime. -/
#check @CharP.ringChar_eq_zero_or_prime

-- Canonical mathlib owners of the same mathematics.
#check @CharP.char_is_prime_or_zero
#check @CharP.exists'
#check @CharP.ringChar_zero_iff_CharZero

end
