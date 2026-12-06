/-
Authors: Yankun Wang
-/

module

public import Mathlib.NumberTheory.SumTwoSquares
public import Mathlib.Algebra.Ring.SumsOfSquares
public import Mathlib.Algebra.Ring.Identities

/-!
# Exercise 2.10.11 (Shoup, Exercise 2.43): a sum of two squares times a sum of two squares

Source: show that if both `u` and `v` are the sum of two squares of integers, then so is their
product `u * v`.

Translation dictionary: "`u` is the sum of two squares of integers" is the existence of integer
witnesses `x, y` with `u = x ^ 2 + y ^ 2`, and likewise `v = a ^ 2 + b ^ 2`; "so is their product
`u * v`" is the existential conclusion `∃ r s : ℤ, u * v = r ^ 2 + s ^ 2`. The reusable
mathematical owners already live in mathlib: the `CommRing`-generic `sq_add_sq_mul`, the explicit
Brahmagupta–Fibonacci closed form `sq_add_sq_mul_sq_add_sq`, and the canonical predicate
`IsSumSq` with its closure law `IsSumSq.mul`. The declarations below are thin source-facing `ℤ`
specializations and bridges over those owners.
-/

public section

namespace Int

/-- Exercise 2.10.11 (1) (Shoup, Exercise 2.43): if `u = x ^ 2 + y ^ 2` and `v = a ^ 2 + b ^ 2` for
integers `u, v, x, y, a, b`, then the product `u * v` is again a sum of two squares of integers,
i.e. `∃ r s : ℤ, u * v = r ^ 2 + s ^ 2`. Direct `ℤ` specialization of mathlib's `sq_add_sq_mul`. -/
theorem sq_add_sq_mul {u v x y a b : ℤ} (hu : u = x ^ 2 + y ^ 2) (hv : v = a ^ 2 + b ^ 2) :
    ∃ r s : ℤ, u * v = r ^ 2 + s ^ 2 :=
  sorry

/-- Exercise 2.10.11 (2) (Shoup, Exercise 2.43), explicit witnesses: the Brahmagupta–Fibonacci
identity over `ℤ`, `(x ^ 2 + y ^ 2) * (a ^ 2 + b ^ 2) = (x * a - y * b) ^ 2 + (x * b + y * a) ^ 2`,
exhibiting the concrete representation `(x * a - y * b, x * b + y * a)` of the product as a sum of
two squares. Thin `ℤ` restatement of `sq_add_sq_mul_sq_add_sq`. -/
theorem sq_add_sq_mul_eq (x y a b : ℤ) :
    (x ^ 2 + y ^ 2) * (a ^ 2 + b ^ 2) = (x * a - y * b) ^ 2 + (x * b + y * a) ^ 2 :=
  sorry

/-- Exercise 2.10.11 (3) (Shoup, Exercise 2.43), predicate form: the integers that are sums of two
squares form a submonoid, so when `u` and `v` are each a sum of two squares of integers then so is
`u * v`. This is the source's "sum of two squares of integers" read through mathlib's canonical
predicate `IsSumSq`; the closure law is the existing `IsSumSq.mul`. -/
theorem isSumSq_mul {u v : ℤ} (hu : IsSumSq u) (hv : IsSumSq v) : IsSumSq (u * v) :=
  sorry

end Int

end

-- Canonical owners cited by this exercise, recorded for reuse:
#check sq_add_sq_mul
#check sq_add_sq_mul_sq_add_sq
#check Nat.sq_add_sq_mul
#check IsSumSq.mul
