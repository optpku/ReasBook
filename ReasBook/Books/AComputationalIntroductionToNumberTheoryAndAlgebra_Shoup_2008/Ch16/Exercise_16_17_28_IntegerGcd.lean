/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch16.Definition_16_17_2
public import Mathlib.RingTheory.Polynomial.Content
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.RingTheory.Polynomial.IntegralNormalization
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.GCDMonoid.Basic

/-! The integer gcd from a rational gcd (Exercise 16.51, PDF p. 482).
Clear all denominators by one common multiplier, retain the primitive part,
and restore the gcd of the two input contents.
-/

public section

namespace Polynomial

/-- The scalar making a nonzero rational polynomial monic. -/
noncomputable def primPartScalar (d : Polynomial ℚ) : ℚ := d.leadingCoeff⁻¹

/-- A common denominator for all nonzero coefficients. -/
noncomputable def denominatorProduct (d : Polynomial ℚ) : ℕ :=
  ∏ i ∈ d.support, (d.coeff i).den

/-- Multiply every coefficient by the same denominator product. -/
noncomputable def integerLift (d : Polynomial ℚ) : Polynomial ℤ :=
  d.sum fun i a ↦ monomial i (a.num * ((denominatorProduct d / a.den : ℕ) : ℤ))

theorem integerLift_map_eq (d : Polynomial ℚ) :
    (integerLift d).map (Int.castRingHom ℚ) = C (denominatorProduct d : ℚ) * d := sorry

/-- The integer lift of a nonzero rational polynomial is a nonzero integer polynomial. -/
theorem integerLift_ne_zero {d : Polynomial ℚ} (hd : d ≠ 0) : integerLift d ≠ 0 :=
  sorry

/-- Denominator clearing of a monic rescaling of `d`: multiply `d` by the nonzero scalar
`primPartScalar d`, then clear denominators. When `d ≠ 0` this is a nonzero `ℤ[X]`-lift of a
monic polynomial. -/
noncomputable def rationalGcdLift (d : Polynomial ℚ) : Polynomial ℤ :=
  integerLift (C (primPartScalar d) * d)

/-- Defining equation of `rationalGcdLift`. -/
theorem rationalGcdLift_def (d : Polynomial ℚ) :
    rationalGcdLift d = integerLift (C (primPartScalar d) * d) :=
  sorry

/-- Rescaling by `primPartScalar` makes a nonzero rational polynomial monic. -/
theorem monic_C_primPartScalar_mul {d : Polynomial ℚ} (hd : d ≠ 0) :
    (C (primPartScalar d) * d).Monic :=
  sorry

/-- For `d ≠ 0`, the integer lift of the monic rescaling is a nonzero integer polynomial whose
image in `ℚ[X]` is a nonzero rational scalar multiple of `d`. -/
theorem rationalGcdLift_spec {d : Polynomial ℚ} (hd : d ≠ 0) :
    rationalGcdLift d ≠ 0 ∧
      ∃ s : ℚ, s ≠ 0 ∧ (rationalGcdLift d).map (Int.castRingHom ℚ) = C s * d :=
  sorry

/-- The primitive part of the denominator-cleared lift of `d`: the explicit `ℤ[X]` datum
underlying `integerGcdOfRat`, determined up to sign. -/
noncomputable def rationalGCDPrimitivePart (d : Polynomial ℚ) : Polynomial ℤ :=
  (integerLift d).primPart

/-- The primitive part `rationalGCDPrimitivePart d` is primitive. -/
theorem rationalGCDPrimitivePart_isPrimitive (d : Polynomial ℚ) (hd : d ≠ 0) :
    IsPrimitive (rationalGCDPrimitivePart d) :=
  sorry

/-- For nonzero `d`, the primitive part, viewed in `ℚ[X]`, is associated to `d`. -/
theorem rationalGCDPrimitivePart_map_associated {d : Polynomial ℚ} (hd : d ≠ 0) :
    Associated ((rationalGCDPrimitivePart d).map (Int.castRingHom ℚ)) d :=
  sorry

/-- Restore the common content, with positive leading coefficient for a
nonzero answer. A zero rational gcd corresponds to two zero input polynomials. -/
@[expose] noncomputable def integerGcdOfRat (g h : Polynomial ℤ) (d : Polynomial ℚ) : Polynomial ℤ :=
  if d = 0 then 0 else
    C (gcd g.content h.content) * normalize (rationalGCDPrimitivePart d)

theorem integerGcdOfRat_spec (g h : Polynomial ℤ) (d : Polynomial ℚ) :
    integerGcdOfRat g h d =
      (if d = 0 then 0 else C (gcd g.content h.content) *
        normalize (rationalGCDPrimitivePart d)) := rfl

end Polynomial
