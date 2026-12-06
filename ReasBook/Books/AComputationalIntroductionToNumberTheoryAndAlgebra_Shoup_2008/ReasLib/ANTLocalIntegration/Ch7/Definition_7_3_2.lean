/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch7.Definition_7_3_2_ConstantPolynomials

/-!
# Definition 7.3.2: constant polynomials

Elements of the coefficient ring `R` are viewed as polynomials in `R[X]` through the canonical
ring homomorphism `Polynomial.C : R →+* R[X]`; the polynomials `Polynomial.C a` are the constant
polynomials, and they form the subring `Polynomial.constantSubring R` of `R[X]`, the range of
`Polynomial.C`.

The bundled subring, its membership/coefficient descriptions, and the ring isomorphism
`R ≃+* constantSubring R` live in the item-local foundation module
`Ch7.Definition_7_3_2_ConstantPolynomials`; the labeled theorem below is the source-facing
entry.
-/

public section

universe u

open Polynomial

namespace Polynomial

/-- Definition 7.3.2: the constant polynomials of `R[X]` are exactly the polynomials obtained by
viewing elements of `R` as polynomials, i.e. the polynomials `Polynomial.C a`; these form the
subring `constantSubring R` of `R[X]`. -/
theorem mem_constantSubring_iff {R : Type u} [CommRing R] (p : R[X]) :
    p ∈ constantSubring R ↔ ∃ a : R, Polynomial.C a = p :=
  sorry

end Polynomial

#check @Polynomial.constantSubring
#check @Polynomial.C_0
#check @Polynomial.coeff_constantSubring_iff
#check @Polynomial.constantSubringEquiv
#check @Polynomial.constantSubringEquiv_apply

end
