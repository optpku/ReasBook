/-
Authors: Yankun Wang
-/

module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.Minpoly.Basic
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RingTheory.Algebraic.Integral

/-!
# Characteristic polynomials over field extensions

For a field `F` and an algebraic extension `E/F`, and `α : E` of degree `d` over `F`,
the characteristic polynomial of `α` from `E` to `F` is `φ ^ ([E : F] / d)` where
`φ = minpoly F α`; in the finite-field setting it is equivalently the product of the
`[E : F]` conjugates of `α`. The degree `d` is the natural degree of `minpoly F α`.

This module records the explicit polynomial datum and its normal-form and evaluation
API so that later norm and trace statements can import it directly.
-/

public section

universe u v

open Polynomial

namespace Ch19.Definition_19_4_2

variable {F : Type u} {E : Type v} [Field F] [Field E] [Algebra F E]

/-- The characteristic polynomial of `α` from `E` to `F`,
`χ = ∏_{i<[E : F]} (X - σ^i α)`, is `φ ^ ([E : F] / d)`, where `φ = minpoly F α`
and `d` is the degree of `α` over `F` (the conjugacy period). It is a polynomial
with coefficients in `F`. -/
@[expose] noncomputable def fieldCharacteristicPolynomial (α : E) : F[X] :=
  minpoly F α ^ (Module.finrank F E / (minpoly F α).natDegree)

/-- Unfolding `fieldCharacteristicPolynomial`: `χ` is
`(minpoly F α) ^ ([E : F] / d)` with `d = (minpoly F α).natDegree`. -/
@[simp] theorem fieldCharacteristicPolynomial_def (α : E) :
    @fieldCharacteristicPolynomial F E _ _ _ α =
      minpoly F α ^ (Module.finrank F E / (minpoly F α).natDegree) := rfl

/-- The degree `d` of `α` over `F`, i.e. the conjugacy period, divides the
extension degree `[E : F]`, so that the exponent `[E : F] / d` is exact. -/
theorem natDegree_minpoly_dvd_finrank [Algebra.IsAlgebraic F E] (α : E) :
    (minpoly F α).natDegree ∣ Module.finrank F E := sorry

/-- The characteristic polynomial of `α` from `E` to `F` vanishes at `α`. -/
theorem fieldCharacteristicPolynomial_eval [FiniteDimensional F E] (α : E) :
    aeval α (@fieldCharacteristicPolynomial F E _ _ _ α) = 0 := sorry

/-- The characteristic polynomial of `α` from `E` to `F` is monic. -/
theorem fieldCharacteristicPolynomial_monic (α : E) :
    (@fieldCharacteristicPolynomial F E _ _ _ α).Monic := sorry

/-- The natural degree of `χ` is `[E : F]`, in an algebraic extension where `d` is the
degree of `α` over `F` and divides `[E : F]`. -/
theorem fieldCharacteristicPolynomial_natDegree [Algebra.IsAlgebraic F E] (α : E)
    (hα : minpoly F α ≠ 0) (hdvd : (minpoly F α).natDegree ∣ Module.finrank F E) :
    (@fieldCharacteristicPolynomial F E _ _ _ α).natDegree =
      Module.finrank F E := sorry

/-- In a zero-dimensional extension `E/F`, the characteristic polynomial of `α` is `1`,
the empty power of the minimal polynomial. -/
theorem fieldCharacteristicPolynomial_eq_one_of_finrank_eq_zero (α : E)
    (h : Module.finrank F E = 0) :
    @fieldCharacteristicPolynomial F E _ _ _ α = 1 := sorry

/-- The characteristic polynomial is monic and therefore nonzero,
including at α=0, where it is a power of X. -/
theorem fieldCharacteristicPolynomial_ne_zero (α : E) :
    @fieldCharacteristicPolynomial F E _ _ _ α ≠ 0 :=
  (fieldCharacteristicPolynomial_monic α).ne_zero

/-- In a finite extension `E/F`, the characteristic polynomial
`χ = ∏_{i < [E : F]} (X - σ^i α)` is the product over `i : Fin [E : F]` of the
linear factors `X - σ^i α`, where `σ` is the Frobenius map of `E` over `F`; since
the factors repeat with period `d = deg α`, this is `φ ^ ([E : F] / d)`. -/
theorem prod_conjugateFactors_eq_map_fieldCharacteristicPolynomial
    [Finite F] [Fintype F] [Finite E] [Algebra.IsAlgebraic F E] (α : E) :
    (∏ i : Fin (Module.finrank F E),
        ((X : E[X]) - C (((FiniteField.frobeniusAlgHom F E)^[i.1]) α))) =
      Polynomial.map (algebraMap F E) (@fieldCharacteristicPolynomial F E _ _ _ α) := sorry

variable (F E) in
/-- The conjugate product is `φ ^ ([E : F] / d)` extended to `E[X]`, where `d` is
the degree of `α` over `F`; this is the source's `χ = φ ^ (k / d)`. -/
theorem prod_conjugateFactors_eq_pow
    [Finite F] [Fintype F] [Finite E] [Algebra.IsAlgebraic F E] (α : E) :
    (∏ i : Fin (Module.finrank F E),
        ((X : E[X]) - C (((FiniteField.frobeniusAlgHom F E)^[i.1]) α))) =
      Polynomial.map (algebraMap F E)
        (minpoly F α ^ (Module.finrank F E / (minpoly F α).natDegree)) :=
  sorry

end Ch19.Definition_19_4_2
