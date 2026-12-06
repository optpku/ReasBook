/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch19.Definition_19_4_2_Conjugates

/-!
# Definition 19.4.2: the characteristic polynomial of `α` from `E` to `F`

For a finite field `F` and a finite algebraic extension `E/F` of degree `k = [E : F]`,
the source defines the polynomial `χ = ∏_{i<k} (X - σ^i α)` for `α : E`, where `σ` is
the Frobenius map of `E` over `F`, and calls it the characteristic polynomial of `α`
from `E` to `F`. Writing `φ = minpoly F α` and `d = φ.natDegree`, one has
`χ = φ ^ (k / d)`, so `χ` is determined by data over `F`.

The concrete `F[X]` owner of `χ` is
`Ch19.Definition_19_4_2.fieldCharacteristicPolynomial`, i.e.
`minpoly F α ^ ([E : F] / (minpoly F α).natDegree)`, defined in the sibling module
`Ch19.Definition_19_4_2_Conjugates`. That module also carries the monicity, vanishing,
degree and conjugate-product API; this file records the source-facing normal form.
-/

public section

universe u v

open Polynomial

namespace Ch19.Definition_19_4_2

variable {F : Type u} {E : Type v} [Field F] [Field E] [Algebra F E]

/-- Definition 19.4.2. The characteristic polynomial `χ` of `α : E` from `E` to `F`
is `φ ^ ([E : F] / d)`, where `φ = minpoly F α` and `d = (minpoly F α).natDegree` is
the degree of `α` over `F`; its image in `E[X]` is the conjugate product
`∏_{i < [E : F]} (X - σ^i α)`. -/
theorem fieldCharacteristicPolynomial_eq_pow (α : E) :
    fieldCharacteristicPolynomial α =
      minpoly F α ^ (Module.finrank F E / (minpoly F α).natDegree) :=
  sorry

end Ch19.Definition_19_4_2
