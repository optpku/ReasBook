/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Coeff

/-!
# Notation 7.3.1: `X` denotes the indeterminate

So as to keep the distinction between ring elements and indeterminates clear, we shall use the
symbol `X` only to denote the latter. Thus `X` is never an element of the coefficient ring `R`,
but is the distinguished polynomial `Polynomial.X : Polynomial R`; ring elements enter `R[X]`
as constant polynomials `Polynomial.C a`. The symbol is only a chosen name for the single
indeterminate, so the same object may equally be written with another symbol such as `Y`.

The canonical mathlib owner is `Polynomial.X`; no alias, local notation, or new
declaration is introduced.
-/

public section

universe u

-- Notation 7.3.1: `X` is the indeterminate of the polynomial ring, not a ring element.
#check @Polynomial.X
-- Notation 7.3.1: ring elements enter `R[X]` as constant polynomials `C a`.
#check @Polynomial.C
-- Notation 7.3.1: the coefficient of `X` itself.
#check @Polynomial.coeff_X
-- Notation 7.3.1: the coefficient of the monomial `X ^ k`.
#check @Polynomial.coeff_X_pow
-- Notation 7.3.1: over a nontrivial ring the indeterminate is not a constant.
#check @Polynomial.X_ne_C
