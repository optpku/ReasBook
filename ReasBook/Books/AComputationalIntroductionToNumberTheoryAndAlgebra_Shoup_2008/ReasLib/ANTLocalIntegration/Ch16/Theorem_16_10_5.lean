/-
Authors: Yankun Wang
-/

module

public import Mathlib.RingTheory.Algebraic.Integral
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Theorem 16.10.5

"A computational introduction to number theory and algebra", §16.6 (*General properties of
extension fields*), printed as `THEOREM 16.24` in the source:

> If `E` is a finite extension of a field `F`, then it is an algebraic extension, and for
> each `α ∈ E`, the degree of `α` over `F` divides `(E : F)`.

The source's `(E : F)` is `Module.finrank F E`, and the degree of `α` over `F` is
`natDegree (minpoly F α)`, the degree of the minimal polynomial of `α` over `F`. Both
conclusions are recorded atomically over an arbitrary finite-dimensional field extension.
-/

@[expose] public section

variable (F E : Type u) [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]

/-- **Theorem 16.10.5 (1)**: a finite extension `E` of a field `F` is an algebraic
extension, i.e. every element of `E` is algebraic over `F`. -/
theorem finiteExtension_isAlgebraic : Algebra.IsAlgebraic F E :=
  Algebra.IsAlgebraic.of_finite F E

/-- **Theorem 16.10.5 (2)**: for a finite extension `E` of a field `F` and each
`α ∈ E`, the degree of `α` over `F` divides the extension degree `(E : F)`, i.e.
`natDegree (minpoly F α) ∣ Module.finrank F E`. -/
theorem minpoly_natDegree_dvd_finrank (α : E) :
    (minpoly F α).natDegree ∣ Module.finrank F E :=
  minpoly.degree_dvd (IsIntegral.of_finite F α)

end
