/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch19.Definition_19_4_2
public import Mathlib.FieldTheory.Finite.Trace
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Monic

/-!
# Remark 19.4.7: norm and trace as coefficients of the characteristic polynomial

For `α : E` over a finite field `F`, `Algebra.norm F α` and `Algebra.trace F E α`
are elements of `F` by construction, so their images under `algebraMap F E` are the
corresponding elements of `E`. In a finite field extension these images are the
product and the sum of the Frobenius conjugates `σ ^ i (α)`; consequently they are
fixed by the Frobenius map `σ`. Writing `χ` for the characteristic polynomial of `α`
over `F` (`Ch19.Definition_19_4_2.fieldCharacteristicPolynomial`), the constant term
of `χ` is `(-1) ^ [E : F] * N_{E/F}(α)` and the coefficient of `X ^ ([E : F] - 1)`
in `χ` is `-Tr_{E/F}(α)`.

In a finite field extension the extension is separable, so no separability
hypothesis is needed beyond `[Finite F]` and `[Finite E]`.
-/

public section

universe u v

open Polynomial

namespace Ch19.Remark_19_4_7

open Ch19.Definition_19_4_2

variable {F : Type u} {E : Type v} [Field F] [Field E] [Algebra F E]

/-- Remark 19.4.7 (1): in a finite field extension, the norm `N_{E/F}(α)`, viewed in
`E` via `algebraMap F E`, is fixed by the Frobenius map `σ`, where `σ` is the
`q = card F` power map. -/
theorem frobenius_fixed_norm [Finite F] [Fintype F] [Finite E] (α : E) :
    FiniteField.frobeniusAlgHom F E (algebraMap F E (Algebra.norm F α)) =
      algebraMap F E (Algebra.norm F α) := sorry

/-- Remark 19.4.7 (2): in a finite field extension, the trace `Tr_{E/F}(α)`, viewed
in `E` via `algebraMap F E`, is fixed by the Frobenius map `σ`. -/
theorem frobenius_fixed_trace [Finite F] [Fintype F] [Finite E] (α : E) :
    FiniteField.frobeniusAlgHom F E (algebraMap F E (Algebra.trace F E α)) =
      algebraMap F E (Algebra.trace F E α) := sorry

/-- Remark 19.4.7 (3): the constant term of the characteristic polynomial `χ` of `α`
over `F` is `(-1) ^ [E : F] * N_{E/F}(α)`. -/
theorem coeff_zero_fieldCharacteristicPolynomial [Finite F] [Finite E] (α : E) :
    (fieldCharacteristicPolynomial α).coeff 0 =
      (-1) ^ Module.finrank F E * Algebra.norm F α := sorry

/-- Remark 19.4.7 (4): the coefficient of `X ^ ([E : F] - 1)` in the characteristic
polynomial `χ` of `α` over `F`, i.e. its next coefficient, is `-Tr_{E/F}(α)`. -/
theorem coeff_finrank_sub_one_fieldCharacteristicPolynomial_eq_neg_trace [Finite F]
    [Finite E] (α : E) :
    (fieldCharacteristicPolynomial α).coeff (Module.finrank F E - 1) =
      -Algebra.trace F E α := sorry

/-- Remark 19.4.7 (5): in positive-dimensional finite field extensions,
`χ` has degree `[E : F]`, so its next coefficient is the coefficient of
`X ^ ([E : F] - 1)` and hence equals `-Tr_{E/F}(α)`. -/
theorem nextCoeff_fieldCharacteristicPolynomial_eq_neg_trace [Finite F] [Finite E]
    (α : E) (h : 0 < Module.finrank F E) :
    (fieldCharacteristicPolynomial α).nextCoeff = -Algebra.trace F E α := sorry

end Ch19.Remark_19_4_7

end
