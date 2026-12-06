/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Polynomial.Derivation

/-!
# Theorem 16.11.1

"A computational introduction to number theory and algebra", §16.7 (*Formal derivatives*):

For a ring `R`, the formal derivative `D` on `R[X]` satisfies:
`D(c) = 0` for `c : R`, `D(X) = 1`, additivity, and the Leibniz rule.

Here `D` is Mathlib's `Polynomial.derivative`; the bundled derivation view is
`Polynomial.derivative' : Derivation R R[X] R[X]`.
-/

@[expose] public section

open Polynomial

/- Theorem 16.11.1: For a commutative semiring `R` and the formal derivative `D` on `R[X]`: (i) `D(c) = 0` for every `c : R`; (ii) `D(X) = 1`; (iii) `D(g + h) = D(g) + D(h)`; (iv) `D(g * h) = D(g) * h + g * D(h)` for all `g h : R[X]`. -/

#check (Polynomial.derivative_C : ∀ {R : Type*} [CommSemiring R] {a : R},
  Polynomial.derivative (Polynomial.C a) = 0)

#check (Polynomial.derivative_X : ∀ {R : Type*} [CommSemiring R],
  Polynomial.derivative (Polynomial.X : Polynomial R) = 1)

#check (Polynomial.derivative_add : ∀ {R : Type*} [CommSemiring R] {f g : Polynomial R},
  Polynomial.derivative (f + g) = Polynomial.derivative f + Polynomial.derivative g)

#check (Polynomial.derivative_mul : ∀ {R : Type*} [CommSemiring R] {f g : Polynomial R},
  Polynomial.derivative (f * g) = Polynomial.derivative f * g + f * Polynomial.derivative g)
