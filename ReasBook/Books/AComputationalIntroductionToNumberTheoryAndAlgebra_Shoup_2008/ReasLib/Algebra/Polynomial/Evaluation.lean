/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Roots

/-!
# Polynomial evaluation and the formal-versus-functional distinction

A polynomial `g : R[X]` defines a function on `R` sending `x` to its value `g(x)`, and this
function is mathlib's canonical evaluation `Polynomial.eval x g`. Evaluation is computed by the
power sum `g(x) = Σᵢ aᵢ xⁱ`, whose coefficients `aᵢ` are the coefficients of the formal
polynomial `g`; that power-sum identity is mathlib's `Polynomial.eval_eq_sum`.

Polynomials are formal expressions rather than the functions they induce: two polynomials are
equal exactly when their coefficients agree, while two polynomial functions are equal exactly when
their values agree at every point of the coefficient ring. The second characterization needs the
coefficient ring to be an infinite integral domain; over a finite or non-reduced ring distinct
polynomials can induce the same function.
-/

@[expose] public section

universe u

namespace Polynomial

/-- Two polynomials over `R` are equal if and only if their coefficient functions are equal. This is
the formal side of the distinction between polynomials and the functions they induce: equality of
polynomials is equality of coefficients, not pointwise equality of values. -/
theorem coeff_eq_iff_eq {R : Type u} [Semiring R] (g h : Polynomial R) :
    g.coeff = h.coeff ↔ g = h :=
  sorry

/-- Two polynomials over an infinite integral domain `R` are equal if and only if they induce the
same function on `R`, i.e. have equal values at every point of `R`. This is the functional side of
the distinction between polynomials and polynomial functions. -/
theorem eval_eq_iff_eq {R : Type u} [CommRing R] [IsDomain R] [Infinite R] (g h : Polynomial R) :
    (∀ x : R, g.eval x = h.eval x) ↔ g = h :=
  sorry

end Polynomial

end
