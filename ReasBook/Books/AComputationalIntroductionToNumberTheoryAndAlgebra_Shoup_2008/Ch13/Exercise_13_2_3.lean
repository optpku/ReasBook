/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.RingTheory.Noetherian.Defs

/-!
# Exercise 13.2.3: `R[X]` is not finitely generated over a nontrivial `R`

Shoup, Section 13.2 (source text labelled `E XERCISE 13.3`): if `R` is a nontrivial commutative
ring, then the `R`-module `R[X]` is not finitely generated. Here `R[X]` is viewed as an
`R`-module through the extension-ring structure of `Polynomial R` (scalar multiplication is
multiplication by constant polynomials), and finitely generated means that the module is
`Submodule.span R` of finitely many elements.
-/

namespace Ch13.Exercise_13_2_3

open Polynomial

universe u

/-- Exercise 13.2.3: if `R` is a nontrivial commutative ring, then the `R`-module of
polynomials `R[X]` is not finitely generated; equivalently, the top submodule
`⊤ : Submodule R R[X]` is not `Submodule.FG`. -/
public theorem polynomial_not_fg (R : Type u) [CommRing R] [Nontrivial R] :
    ¬ (⊤ : Submodule R R[X]).FG := sorry

/-- Exercise 13.2.3 (span form): if `R` is a nontrivial commutative ring, then no finite set
of polynomials spans `R[X]` as an `R`-module. -/
public theorem polynomial_not_fg_span (R : Type u) [CommRing R] [Nontrivial R] :
    ¬ ∃ s : Finset R[X], Submodule.span R (s : Set R[X]) = ⊤ := sorry

end Ch13.Exercise_13_2_3
