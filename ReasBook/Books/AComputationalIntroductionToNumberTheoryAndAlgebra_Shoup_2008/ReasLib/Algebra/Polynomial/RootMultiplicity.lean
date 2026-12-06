/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.Algebra.Polynomial.FieldDivision

/-!
# Root multiplicity and coefficients of a shifted polynomial

For a nonzero polynomial `g` over a commutative ring and a scalar `x`, mathlib's
`Polynomial.rootMultiplicity x g` is the largest exponent `m` such that `X - C x` to the power `m`
divides `g`. The quotient `g /ₘ (X - C x) ^ m` then does not vanish at `x`, so that `g` factors as
`(X - C x) ^ m * q` with `q.eval x ≠ 0`.

This file records that decomposition, the uniqueness of both the exponent and the quotient, and
the consequence for the coefficients of the shifted polynomial `g.comp (X + C x)`: all
coefficients below the multiplicity vanish, and the coefficient at the multiplicity is the value
of the quotient at `x`.
-/

@[expose] public section

universe u

namespace Polynomial

/-- Every nonzero polynomial `g` over a commutative ring factors as `(X - C x) ^ m * q` for some
`m ≤ g.natDegree` and some polynomial `q` with `q.eval x ≠ 0`; moreover every such pair
`(m, q)` is determined uniquely. -/
theorem rootMultiplicity_decomposition {R : Type u} [CommRing R] {g : R[X]} (hg : g ≠ 0)
    {k : ℕ} (hk : g.natDegree = k) (x : R) :
    (∃ m : ℕ, m ≤ k ∧ ∃ q : R[X], g = (X - C x) ^ m * q ∧ q.eval x ≠ 0) ∧
      (∀ m : ℕ, ∀ q : R[X], g = (X - C x) ^ m * q → q.eval x ≠ 0 →
        m = g.rootMultiplicity x ∧ q = g /ₘ (X - C x) ^ g.rootMultiplicity x) :=
  sorry

/-- If a nonzero polynomial `g` factors as `(X - C x) ^ m * q` with `q.eval x ≠ 0`, then `m` is
the root multiplicity of `g` at `x`. -/
theorem rootMultiplicity_eq_of_eq_pow_mul {R : Type u} [CommRing R] {g : R[X]} (hg0 : g ≠ 0)
    {m : ℕ} {x : R} {q : R[X]} (hg : g = (X - C x) ^ m * q) (hq : q.eval x ≠ 0) :
    m = g.rootMultiplicity x :=
  sorry

/-- If a nonzero polynomial `g` factors as `(X - C x) ^ m * q` with `q.eval x ≠ 0`, then `m` is
the root multiplicity of `g` at `x` and `q` is the quotient of `g` by `(X - C x) ^ m`. -/
theorem divByMonic_pow_rootMultiplicity_eq_of_eq_pow_mul {R : Type u} [CommRing R] {g : R[X]}
    (hg0 : g ≠ 0) {k : ℕ} (hk : g.natDegree = k) {x : R} {m : ℕ} {q : R[X]}
    (hg : g = (X - C x) ^ m * q) (hq : q.eval x ≠ 0) :
    m = g.rootMultiplicity x ∧ q = g /ₘ (X - C x) ^ g.rootMultiplicity x :=
  sorry

/-- For a nonzero polynomial `g` and a scalar `x`, the shifted polynomial `g.comp (X + C x)` has
vanishing coefficients below the root multiplicity `m = g.rootMultiplicity x`; its coefficient at
`m` equals the value at `x` of the quotient `g /ₘ (X - C x) ^ m`, and is nonzero. -/
theorem coeff_comp_add_zero_of_rootMultiplicity {R : Type u} [CommRing R] {g : R[X]}
    (hg : g ≠ 0) {k : ℕ} (hk : g.natDegree = k) (x : R) :
    (∀ i : ℕ, i < g.rootMultiplicity x → (g.comp (X + C x)).coeff i = 0) ∧
      (g.comp (X + C x)).coeff (g.rootMultiplicity x) =
        (g /ₘ (X - C x) ^ g.rootMultiplicity x).eval x ∧
      (g.comp (X + C x)).coeff (g.rootMultiplicity x) ≠ 0 :=
  sorry

end Polynomial

end
