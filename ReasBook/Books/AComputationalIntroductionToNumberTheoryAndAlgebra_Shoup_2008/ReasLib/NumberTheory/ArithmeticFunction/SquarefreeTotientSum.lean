/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/

module

public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Nat.Squarefree

/-!
# Square-free numbers and a Möbius–totient divisor sum

For every positive natural number `n`, the divisor sum `∑_{d ∣ n} μ(d)^2 * φ(d)` equals `n` exactly
when `n` is square-free. Since `μ(d)^2` is the indicator of the square-free numbers, the sum
ranges in effect over the square-free divisors of `n`, and the identity holds precisely when
every divisor of `n` is square-free.

The sum is evaluated in `ℤ`, so that the signed Möbius weight `μ(d)` is kept on the surface of
the statement, and the natural number `n` is compared with its integer image.
-/

public section

open Finset
open scoped ArithmeticFunction.Moebius

namespace ArithmeticFunction

/-- A square-free natural number `n` satisfies `∑_{d ∣ n} μ(d)^2 * φ(d) = n`: every divisor
contributes its totient exactly when it is square-free. -/
theorem mobius_sq_mul_totient_sum_eq_of_squarefree {n : ℕ} (hn : Squarefree n) :
    (∑ d ∈ n.divisors, (μ d) ^ 2 * (d.totient : ℤ)) = n :=
  sorry

/-- If `n > 0` and the Möbius–totient divisor sum `∑_{d ∣ n} μ(d)^2 * φ(d)` equals `n`, then `n` is
square-free. -/
theorem squarefree_of_mobius_sq_mul_totient_sum_eq {n : ℕ} (hn : 0 < n)
    (h : (∑ d ∈ n.divisors, (μ d) ^ 2 * (d.totient : ℤ)) = n) : Squarefree n :=
  sorry

/-- A positive natural number `n` is square-free if and only if
`∑_{d ∣ n} μ(d)^2 * φ(d) = n`. -/
theorem mobius_sq_mul_totient_sum_eq_iff_squarefree (n : ℕ) (hn : 0 < n) :
    (∑ d ∈ n.divisors, (μ d) ^ 2 * (d.totient : ℤ)) = n ↔ Squarefree n :=
  sorry

end ArithmeticFunction
