/-
Authors: Yankun Wang
-/

module

public import Mathlib.NumberTheory.ArithmeticFunction.Defs
public import Mathlib.NumberTheory.Divisors

/-!
# Definition 2.11.2: the Dirichlet product of two arithmetic functions

Source (Shoup, §2.9 "Summations over divisors", Definition 2.11.2): for arithmetic functions `f`
and `g`, the *Dirichlet product* `f ⋆ g` is the arithmetic function whose value at `n` is

  `(f ⋆ g)(n) = ∑_{d ∣ n} f d * g (n / d)`,

the sum over all positive divisors `d` of `n`; equivalently, in the more symmetric presentation,

  `(f ⋆ g)(n) = ∑_{n = d₁ d₂} f d₁ * g d₂`,

the sum over all pairs `(d₁, d₂)` of positive integers with `d₁ * d₂ = n`.

Mathlib owns arithmetic functions as `ArithmeticFunction R` and the Dirichlet product as the
multiplication `*` on them; its symmetric value formula is `ArithmeticFunction.mul_apply` over
`n.divisorsAntidiagonal`. Below, clause (1) states the source's divisor-sum form as a bridge to
mathlib's product, and clause (2) records the canonical symmetric formula directly.
-/

public section

open Finset

namespace ArithmeticFunction

/-- Definition 2.11.2 (1): the Dirichlet product `f * g` of two arithmetic functions, in the
source's primary divisor-sum form `(f * g)(n) = ∑_{d ∣ n} f d * g (n / d)`, the sum being over
all positive divisors `d` of `n` (recorded as `d ∈ n.divisors`). -/
theorem dirichletProduct_apply_divisors {R : Type u} [Semiring R]
    (f g : ArithmeticFunction R) (n : ℕ) (hn : 0 < n) :
    (f * g) n = ∑ d ∈ n.divisors, f d * g (n / d) :=
  sorry

/-- Definition 2.11.2 (2): the Dirichlet product `f * g` of two arithmetic functions, in the
source's more symmetric pair-sum form `(f * g)(n) = ∑_{n = d₁ d₂} f d₁ * g d₂`, the sum being
over all pairs `(d₁, d₂)` of positive integers with `d₁ * d₂ = n`. This is exactly mathlib's
`ArithmeticFunction.mul_apply` over `n.divisorsAntidiagonal`, whose members are exactly those
positive pairs. -/
theorem dirichletProduct_apply_antidiagonal {R : Type u} [Semiring R]
    (f g : ArithmeticFunction R) (n : ℕ) :
    (f * g) n = ∑ p ∈ n.divisorsAntidiagonal, f p.1 * g p.2 :=
  sorry

end ArithmeticFunction

end
