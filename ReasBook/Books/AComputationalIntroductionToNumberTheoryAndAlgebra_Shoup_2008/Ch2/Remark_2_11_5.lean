/-
Authors: Yankun Wang
-/

module

public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.Data.Nat.Totient

/-!
# Remark 2.11.5: the Möbius inversion formula as a tool

The source remark (§2.9) presents the *Möbius inversion formula* as a reusable tool and announces
that it yields a short proof of the following fact (Shoup Theorem 2.40): for every positive integer
`n`, `∑_{d ∣ n} φ d = n`.

In divisor-sum form the inversion formula reads

  `F n = ∑_{d ∣ n} f d` for all positive integers `n`
    ⟺ `f n = ∑_{d ∣ n} μ d * F (n / d)` for all positive integers `n`,

i.e. `F = 1 ⋆ f ⟺ f = μ ⋆ F` in the Dirichlet product.

Both contents are already owned by mathlib: the inversion formula in its Dirichlet-product and
divisor-sum presentations by `ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq` /
`ArithmeticFunction.sum_eq_iff_sum_smul_moebius_eq` together with the Dirichlet-product
identities `ArithmeticFunction.moebius_mul_coe_zeta` and
`ArithmeticFunction.coe_zeta_mul_moebius`, and the announced totient fact `∑_{d ∣ n} φ d = n`
by `Nat.sum_totient`. The remark introduces no new object, so the labelled entry below is a
canonical-reuse `#check` block naming those owners rather than a new declaration, alias, or
wrapper.
-/

public section

open ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

/- Remark 2.11.5: the Möbius inversion formula as a tool. For arbitrary `f F : ℕ → R` over a
`NonAssocRing R`, the divisor-sum equation `∑_{d ∣ n} f d = F n` for all positive `n` holds if
and only if `∑_{d ∣ n} μ d * F (n / d) = f n` for all positive `n`. -/

#check (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq : ∀ {R : Type*} [NonAssocRing R]
  {f F : ℕ → R}, (∀ n, 0 < n → ∑ i ∈ n.divisors, f i = F n) ↔
    ∀ n, 0 < n → ∑ x ∈ n.divisorsAntidiagonal, (μ x.fst : R) * F x.snd = f n)

/- Remark 2.11.5 (2): the announced totient fact of Shoup Theorem 2.40: for every `n : ℕ`,
the divisors of `n` sum to `n` under Euler's totient, `∑_{d ∣ n} φ d = n`. -/

#check (Nat.sum_totient : ∀ n : ℕ, n.divisors.sum Nat.totient = n)

/-! Companion canonical owners underlying the two entries above and their variants. -/

#check ArithmeticFunction.sum_eq_iff_sum_smul_moebius_eq
#check ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq_on
#check ArithmeticFunction.moebius_mul_coe_zeta
#check ArithmeticFunction.coe_zeta_mul_moebius
#check ArithmeticFunction.coe_zeta_mul_apply
#check Nat.sum_totient'
