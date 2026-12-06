/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.RingTheory.Ideal.Defs

/-!
# Exercise 7.5.3: a closure criterion for ideals of `R[X]`

Shoup, Exercise 7.27 (§7.3 "Ideals and quotient rings"): let `R` be a ring and let `I` be a
non-empty subset of `R[X]` closed under addition, under multiplication by constant polynomials
`C r` (`r : R`), and under multiplication by `X`. Then `I` is an ideal of `R[X]`.

Mathlib's `Ideal R[X]` is a bundled `Submodule R[X] R[X]`, i.e. a set closed under `0`, addition,
and multiplication on the left by elements of `R[X]`. The source's closure under `X` and under
constants interacts through `Polynomial.X_mul : X * p = p * X` and the coefficient expansion
`p = p.coeff 0 + p.erase 0 * X`.
-/

public section

universe u

namespace Ch7

open Polynomial

/-- A non-empty subset `I` of `R[X]` closed under addition, under multiplication by constant
polynomials `C r` (`r : R`), and under multiplication by `X`. -/
def IsIdealClosureSet {R : Type u} [Ring R] (I : Set R[X]) : Prop :=
  I.Nonempty ∧ (∀ a ∈ I, ∀ b ∈ I, a + b ∈ I) ∧
    (∀ a ∈ I, ∀ r : R, C r * a ∈ I) ∧ (∀ a ∈ I, X * a ∈ I)

/-- Exercise 7.5.3 (Shoup, Exercise 7.27): if `I` is a non-empty subset of `R[X]` closed under
addition, multiplication by elements of `R`, and multiplication by `X`, then `I` is an ideal of
`R[X]`; that is, `I` is the carrier of some bundled `J : Ideal R[X]`. -/
theorem exercise_7_5_3_closure_implies_isIdeal {R : Type u} [Ring R] {I : Set R[X]}
    (hI : IsIdealClosureSet I) : ∃ J : Ideal R[X], (J : Set R[X]) = I :=
  sorry

/-- The closure conditions of `IsIdealClosureSet` are exactly non-emptiness, additive closure,
closure under constant multiplication, and closure under multiplication by `X`. -/
theorem IsIdealClosureSet_spec {R : Type u} [Ring R] {I : Set R[X]} :
    IsIdealClosureSet I ↔
      I.Nonempty ∧ (∀ a ∈ I, ∀ b ∈ I, a + b ∈ I) ∧
        (∀ a ∈ I, ∀ r : R, C r * a ∈ I) ∧ (∀ a ∈ I, X * a ∈ I) :=
  sorry

end Ch7

end
