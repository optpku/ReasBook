/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.Algebra.Polynomial.PrimitiveExamples

public section

namespace Polynomial

/-- Example 16.17.7 (1): the polynomial `f = 4X^2 + 6X + 20` in `ℤ[X]` is not primitive. -/
theorem fourXsqAddSixXAddTwenty_not_isPrimitive :
    ¬ ReasLib.Polynomial.fourXsqAddSixXAddTwenty.IsPrimitive :=
  ReasLib.Polynomial.fourXsqAddSixXAddTwenty_not_isPrimitive

/-- Example 16.17.7 (2): in `ℤ[X]` one has `f = 2 f'`, i.e.
`4X^2 + 6X + 20 = 2 · (2X^2 + 3X + 10)`. -/
theorem fourXsqAddSixXAddTwenty_eq_two_mul :
    ReasLib.Polynomial.fourXsqAddSixXAddTwenty =
      Polynomial.C (2 : ℤ) * ReasLib.Polynomial.twoXsqAddThreeXAddTen :=
  ReasLib.Polynomial.fourXsqAddSixXAddTwenty_eq_two_mul

/-- Example 16.17.7 (3): the polynomial `f' = 2X^2 + 3X + 10` in `ℤ[X]` is primitive. -/
theorem twoXsqAddThreeXAddTen_isPrimitive :
    ReasLib.Polynomial.twoXsqAddThreeXAddTen.IsPrimitive :=
  ReasLib.Polynomial.twoXsqAddThreeXAddTen_isPrimitive

end Polynomial

-- Canonical promoted declarations.
#check (ReasLib.Polynomial.fourXsqAddSixXAddTwenty : Polynomial ℤ)
#check (ReasLib.Polynomial.twoXsqAddThreeXAddTen : Polynomial ℤ)
#check (ReasLib.Polynomial.fourXsqAddSixXAddTwenty_not_isPrimitive :
  ¬ ReasLib.Polynomial.fourXsqAddSixXAddTwenty.IsPrimitive)
#check (ReasLib.Polynomial.fourXsqAddSixXAddTwenty_eq_two_mul :
  ReasLib.Polynomial.fourXsqAddSixXAddTwenty =
    Polynomial.C (2 : ℤ) * ReasLib.Polynomial.twoXsqAddThreeXAddTen)
#check (ReasLib.Polynomial.twoXsqAddThreeXAddTen_isPrimitive :
  ReasLib.Polynomial.twoXsqAddThreeXAddTen.IsPrimitive)
