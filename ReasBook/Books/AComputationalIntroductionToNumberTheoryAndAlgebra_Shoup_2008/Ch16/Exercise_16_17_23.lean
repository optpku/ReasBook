/-
Authors: Yankun Wang
-/

module

public import Mathlib.RingTheory.Polynomial.Quotient
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.Algebra.Ring.Int.Field
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.RingTheory.Int.Basic

/-!
# Exercise 16.17.23: `ℤ[X]` and `F[X, Y]` are UFDs but not PIDs

Source (Shoup, Exercise 16.45): "Show that neither `ℤ[X]` nor `F[X, Y]` (where `F` is a field)
are PIDs (even though they are UFDs)."

The two independent clauses are stated as separate labeled theorems:

* clause (1): `ℤ[X]` is not a principal ideal ring;
* clause (2): for every field `F`, `F[X, Y]` is not a principal ideal ring.

Translation bridges: "PID" is mathlib's `IsPrincipalIdealRing`, "UFD" is
`UniqueFactorizationMonoid`, the univariate polynomial ring `ℤ[X]` is `Polynomial ℤ`, and the
two-variable ring `F[X, Y]` is `MvPolynomial (Fin 2) F` (equivalently `F[X][Y]`, identified via
`MvPolynomial.finSuccEquiv`). The univariate engine is
`Ideal.IsField.of_isPrincipalIdealRing_polynomial`. The source's parenthetical "even though they
are UFDs" is the existing instance `Polynomial.uniqueFactorizationMonoid` (for
`Polynomial ℤ`) and `MvPolynomial.uniqueFactorizationMonoid` (for `MvPolynomial (Fin 2) F`),
recorded by the `example`/`#check` reuse block below rather than a new wrapper declaration.
-/

public section

universe u

/-- Exercise 16.17.23 (1): `ℤ[X]` is not a PID (`IsPrincipalIdealRing`). If `Polynomial ℤ` were a
principal ideal ring then, by `Ideal.IsField.of_isPrincipalIdealRing_polynomial`, the coefficient
ring `ℤ` would be a field, which `Int.not_isField` refutes. The non-PID claim is the source's
assertion, not an assumption. -/
theorem not_isPrincipalIdealRing_intPolynomial : ¬ IsPrincipalIdealRing (Polynomial ℤ) :=
  sorry

/-- Exercise 16.17.23 (2): for every field `F`, the two-variable polynomial ring `F[X, Y]` is not
a PID (`IsPrincipalIdealRing`); here `F[X, Y]` is `MvPolynomial (Fin 2) F`, equivalently
`F[X][Y]`. If `MvPolynomial (Fin 2) F` were a principal ideal ring then, transported by
`MvPolynomial.finSuccEquiv` to `Polynomial (MvPolynomial (Fin 1) F)`,
`IsPrincipalIdealRing.of_surjective` for `Polynomial.C` would make `MvPolynomial (Fin 1) F` a
principal ideal ring, and `Ideal.IsField.of_isPrincipalIdealRing_polynomial` would make it a
field, contradiction. -/
theorem not_isPrincipalIdealRing_mvPolynomial (F : Type u) [Field F] :
    ¬ IsPrincipalIdealRing (MvPolynomial (Fin 2) F) :=
  sorry

-- The source's parenthetical "even though they are UFDs" is the existing mathlib instance API,
-- reused here without a new owner.
#check Polynomial.uniqueFactorizationMonoid
#check MvPolynomial.uniqueFactorizationMonoid

example : UniqueFactorizationMonoid (Polynomial ℤ) := inferInstance

example (F : Type u) [Field F] : UniqueFactorizationMonoid (MvPolynomial (Fin 2) F) :=
  inferInstance

end
