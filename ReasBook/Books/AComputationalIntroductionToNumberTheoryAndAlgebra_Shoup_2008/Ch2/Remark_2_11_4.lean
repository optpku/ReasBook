/-
Authors: Yankun Wang
-/

module

public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-!
# Remark 2.11.4: the Möbius inversion formula (divisor-sum form)

The source remark (§2.9) restates the Möbius inversion formula, Shoup Theorem 2.39, in divisor-sum
form: for arithmetic functions `f` and `F`,

  `F n = ∑_{d ∣ n} f d` for all positive integers `n`
    ⟺ `f n = ∑_{d ∣ n} μ d * F (n / d)` for all positive integers `n`,

equivalently `F = 1 ⋆ f ⟺ f = μ ⋆ F` in the Dirichlet product. The canonical owner already exists
in mathlib as `ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq`, so the labelled entry below is a
thin, source-faithful bridge to it rather than a new primitive object.
-/

public section

open ArithmeticFunction
open scoped ArithmeticFunction.Moebius

/-
Remark 2.11.4: the Möbius inversion formula in the divisor-sum form stated in the source:
`F n = ∑_{d ∣ n} f d` for all positive integers `n` if and only if
`f n = ∑_{d ∣ n} μ d * F (n / d)` for all positive integers `n`. This is the canonical owner
`ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq`, restated with the source's own names `f` and `F`
and with the positivity guard `0 < n` matching the source's quantifier over positive integers. -/
#check (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq :
  ∀ {R : Type*} [NonAssocRing R] {f F : ℕ → R},
    (∀ n, 0 < n → ∑ i ∈ n.divisors, f i = F n) ↔
      ∀ n, 0 < n → ∑ x ∈ n.divisorsAntidiagonal, (μ x.fst : R) * F x.snd = f n)

/-! Canonical owners cited by this remark, recorded for reuse:

* `ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq` — Möbius inversion for functions to a `Ring`
  (the multiplicative divisor-sum form used above).
* `ArithmeticFunction.sum_eq_iff_sum_smul_moebius_eq` — the `AddCommGroup` (additive) variant.
* `ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq_on` — set-restricted variant.
* `ArithmeticFunction.moebius_mul_coe_zeta` — `μ ⋆ 1 = I`; `coe_zeta_mul_moebius` — `1 ⋆ μ = I`.
* `ArithmeticFunction.coe_zeta_mul_apply` — `(1 ⋆ f) n = ∑_{d ∣ n} f d`. -/

#check ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq
#check ArithmeticFunction.sum_eq_iff_sum_smul_moebius_eq
#check ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq_on
#check ArithmeticFunction.moebius_mul_coe_zeta
#check ArithmeticFunction.coe_zeta_mul_apply
