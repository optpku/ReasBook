/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch19.Definition_19_4_2_Conjugates
public import Mathlib.Algebra.Polynomial.BigOperators

/-!
# Definition 19.4.1: the conjugate product defining the characteristic polynomial

For a finite field extension `E/F` of degree `ℓ = [E : F]` and `α : E`, the source defines
`χ = ∏_{i=0}^{ℓ-1} (X - σ^i α)`, where `σ` is the `q`-power Frobenius of `E` over `F`.
It observes that `χ` has coefficients in `F` and that `χ = φ ^ (ℓ / k)`, where
`φ = minpoly F α` and `k` is the degree of `α` over `F`.

The `F`-coefficient datum is owned by
`Ch19.Definition_19_4_2.fieldCharacteristicPolynomial`; the declarations below expose the
source's product as the image of that polynomial in `E[X]` and as its power form.
-/

public section

universe u v

open Polynomial

namespace Ch19.Definition_19_4_1

variable {F : Type u} {E : Type v} [Field F] [Fintype F] [Finite F] [Field E] [Finite E]
  [Algebra F E]

/-- Definition 19.4.1. For `α : E`, the conjugate product
`∏_{i < ℓ} (X - σ^i α)` of `α : E` over `F`, where `ℓ = [E : F]` and `σ` is the
`q`-power Frobenius of `E` over `F`, equals the image in `E[X]` of the `F`-coefficient
polynomial `fieldCharacteristicPolynomial α = φ ^ (ℓ / k)`, where
`φ = minpoly F α` and `k = (minpoly F α).natDegree` is the degree of `α` over `F`. -/
theorem conjugateProduct_eq_map_fieldCharacteristicPolynomial [Algebra.IsAlgebraic F E]
    (α : E) :
    (∏ i : Fin (Module.finrank F E),
        ((X : E[X]) - C (((FiniteField.frobeniusAlgHom F E)^[i.1]) α))) =
      Polynomial.map (algebraMap F E)
        (@Ch19.Definition_19_4_2.fieldCharacteristicPolynomial F E _ _ _ α) :=
  sorry

/-- The `F`-coefficient characteristic polynomial `χ` attached to `α : E`: the
concrete `F[X]` datum whose image in `E[X]` is the conjugate product. -/
@[expose] noncomputable def conjugateCharacteristicPolynomial (α : E) : F[X] :=
  @Ch19.Definition_19_4_2.fieldCharacteristicPolynomial F E _ _ _ α

/-- The conjugate product has coefficients in `F`: it is the image under
`Polynomial.map (algebraMap F E)` of the polynomial `conjugateCharacteristicPolynomial α`
over `F`. -/
theorem map_conjugateCharacteristicPolynomial [Algebra.IsAlgebraic F E] (α : E) :
    Polynomial.map (algebraMap F E) (conjugateCharacteristicPolynomial α) =
      ∏ i : Fin (Module.finrank F E),
        ((X : E[X]) - C (((FiniteField.frobeniusAlgHom F E)^[i.1]) α)) :=
  sorry

end Ch19.Definition_19_4_1
