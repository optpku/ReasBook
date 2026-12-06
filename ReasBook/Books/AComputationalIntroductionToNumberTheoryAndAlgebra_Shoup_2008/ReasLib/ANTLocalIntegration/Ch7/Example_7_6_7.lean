/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch7.Example_7_6_7_CoefficientMap
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch7.Example_7_6_7_Kernel
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch7.Example_7_6_6

/-!
# Example 7.6.7: reduction of integer polynomials modulo `n`

Shoup, Example 7.47 (item label `Example 7.6.7`): the cast `a ↦ (a : ZMod n)` extends
coefficientwise to a surjective ring homomorphism `intModN n : ℤ[X] →+* (ZMod n)[X]` sending
`∑ᵢ aᵢXⁱ` to `∑ᵢ (aᵢ : ZMod n) Xⁱ`. A polynomial reduces to zero exactly when `n` divides each
of its coefficients, so the kernel is `nℤ[X] = intIdeal n`. The source's `ZMod n[X]` is mathlib's
`Polynomial (ZMod n)`; the concrete data owners live in the sibling modules
`Ch7.Example_7_6_7_CoefficientMap` and `Ch7.Example_7_6_7_Kernel`.
-/

@[expose] public section

open Polynomial

namespace Ch7.Example_7_6_7

/-- Example 7.6.7: the reduction map sends `g = ∑ i ∈ g.support, aᵢ Xⁱ` to
`∑ i ∈ g.support, (aᵢ : ZMod n) Xⁱ`. -/
theorem example_7_6_7_eq_sum (n : ℕ) (g : Polynomial ℤ) :
    intModN n g = ∑ i ∈ g.support, Polynomial.C (g.coeff i : ZMod n) * Polynomial.X ^ i :=
  Ch7.example_7_6_6_mapRingHom_eq_sum (Int.castRingHom (ZMod n)) g

/-- Example 7.6.7 (1): the coefficientwise reduction `ℤ[X] →+* (ZMod n)[X]` is surjective. -/
theorem example_7_6_7_surjective (n : ℕ) : Function.Surjective (intModN n) :=
  intModNSurjective n

/-- Example 7.6.7 (2): the kernel of the reduction is the ideal `nℤ[X]` of polynomials all of whose
coefficients are divisible by `n`. -/
theorem example_7_6_7_kernel (n : ℕ) : RingHom.ker (intModN n) = intIdeal n :=
  kernel_eq_intIdeal n

/-- Example 7.6.7 (3): the `m`-th coefficient of `g` reduces to the `m`-th coefficient of `ḡ`. -/
theorem example_7_6_7_coeff (n : ℕ) (g : Polynomial ℤ) (m : ℕ) :
    (intModN n g).coeff m = (g.coeff m : ZMod n) :=
  coeff_intModN n g m

/-- Example 7.6.7 (4): `ḡ = 0` if and only if `n` divides every coefficient of
`g = ∑ᵢ aᵢXⁱ`. -/
theorem example_7_6_7_zero_iff_coeff_dvd (n : ℕ) (g : Polynomial ℤ) :
    intModN n g = 0 ↔ ∀ m : ℕ, (n : ℤ) ∣ g.coeff m := sorry

end Ch7.Example_7_6_7
