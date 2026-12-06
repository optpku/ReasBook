/-
Authors: Yankun Wang
-/

module

public import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# Exercise 16.17.27: irreducibility of `X^2 + Y^2 - 1` over a field

Source (Shoup, Exercise 16.50): let `F` be a field, and consider the ring of bivariate
polynomials `F[X, Y]`. Show that `X^2 + Y^2 - 1` is irreducible in this ring, provided `F`
does not have characteristic `2`. What happens if `F` has characteristic `2`?

Translation bridges: `F[X, Y]` is mathlib's `MvPolynomial (Fin 2) F`, with `X = MvPolynomial.X 0`
and `Y = MvPolynomial.X 1`; the concrete polynomial is `MvPolynomial.X 0 ^ 2 +
MvPolynomial.X 1 ^ 2 - 1`. "`F` does not have characteristic `2`" is stated as `(2 : F) ≠ 0`, and
"`F` has characteristic `2`" as `(2 : F) = 0`.

The answer to the characteristic `2` question is unconditional reducibility: in characteristic
`2` one has `X^2 + Y^2 = (X + Y)^2`, so the polynomial factors as
`(X + Y + 1) * (X + Y - 1)`, a product of two nonunits (clause (2)).
-/

@[expose] public section

universe u

/-- Exercise 16.50, characteristic `2` case: if `R` is a commutative ring with `(2 : R) = 0`,
then `X^2 + Y^2 - 1` is reducible in `MvPolynomial (Fin 2) R`: it equals
`(X 0 + X 1 + 1) * (X 0 + X 1 - 1)`, a product of two nonunits. A field instance is not needed,
and the statement specializes to fields of characteristic `2`. -/
theorem exercise_16_17_27_char_two_reducible
    {R : Type u} [CommRing R] (h2 : (2 : R) = 0) :
    ¬ Irreducible
        (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 - 1 : MvPolynomial (Fin 2) R)
  :=
  sorry

/-- Companion to the characteristic `2` case: in any commutative ring with `(2 : R) = 0`, the
product `(X 0 + X 1 + 1) * (X 0 + X 1 - 1)` is the cross term of `(X 0 + X 1) ^ 2` minus one,
i.e. the factorized form of `X^2 + Y^2 - 1`. -/
theorem exercise_16_17_27_char_two_factorization
    {R : Type u} [CommRing R] (h2 : (2 : R) = 0) :
    (MvPolynomial.X 0 + MvPolynomial.X 1 + 1) * (MvPolynomial.X 0 + MvPolynomial.X 1 - 1) =
      (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 - 1 : MvPolynomial (Fin 2) R)
  :=
  sorry

/-- Exercise 16.17.27 (1): for a field `F` with `(2 : F) ≠ 0`, i.e. of characteristic not `2`,
the polynomial `X^2 + Y^2 - 1` is irreducible in `MvPolynomial (Fin 2) F`, i.e. in `F[X, Y]`
with `X = X 0` and `Y = X 1`. -/
theorem exercise_16_17_27_irreducible_X_sq_add_Y_sq_sub_one
    (F : Type u) [Field F] (h2 : (2 : F) ≠ 0) :
    Irreducible (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 - 1 : MvPolynomial (Fin 2) F)
  :=
  sorry
