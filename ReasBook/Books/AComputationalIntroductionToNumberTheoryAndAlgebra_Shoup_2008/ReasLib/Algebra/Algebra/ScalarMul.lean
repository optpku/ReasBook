/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.Group.Action.Defs

/-!
# Scalar multiplication in a commutative algebra

For a commutative semiring `R` and a commutative semiring `E` that is an `R`-algebra, scalar
multiplication distributes over the ring multiplication of `E` up to the scalar product:
`(c • α) * (d • β) = (c * d) • (α * β)`. Consequently the multiplicative power of a scalar
multiple is the scalar multiple of the power, `(c • α) ^ k = c ^ k • α ^ k`.
-/

public section

namespace ReasLib.Algebra

universe u

variable {R E : Type u}

/-- In a commutative algebra `E` over a commutative semiring `R`, the product of scalar multiples
equals the scalar multiple of the product: `(c • α) * (d • β) = (c * d) • (α * β)`. -/
theorem smul_mul_smul_eq_smul_mul [CommSemiring R] [CommSemiring E] [Algebra R E]
    (c d : R) (α β : E) : (c • α) * (d • β) = (c * d) • (α * β) := by
  simp only [Algebra.smul_def, map_mul]
  ac_rfl

/-- In a commutative algebra `E` over a commutative ring `R`, the power of a scalar multiple
equals the scalar multiple of the power: `(c • α) ^ k = c ^ k • α ^ k`. -/
theorem smul_pow_eq_smul_pow [CommRing R] [CommRing E] [Algebra R E]
    (c : R) (α : E) (k : ℕ) : (c • α) ^ k = c ^ k • α ^ k := by
  simp only [Algebra.smul_def, mul_pow, map_pow]

end ReasLib.Algebra
