/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/

module

public import Mathlib.RingTheory.Polynomial.Content

public section

namespace ReasLib.Polynomial

/-- The integer polynomial `4 X ^ 2 + 6 X + 20`. -/
noncomputable def fourXsqAddSixXAddTwenty : Polynomial ℤ :=
  Polynomial.C (4 : ℤ) * Polynomial.X ^ 2 + Polynomial.C (6 : ℤ) * Polynomial.X +
    Polynomial.C (20 : ℤ)

/-- The integer polynomial `2 X ^ 2 + 3 X + 10`. -/
noncomputable def twoXsqAddThreeXAddTen : Polynomial ℤ :=
  Polynomial.C (2 : ℤ) * Polynomial.X ^ 2 + Polynomial.C (3 : ℤ) * Polynomial.X +
    Polynomial.C (10 : ℤ)

/-- The integer polynomial `4 X ^ 2 + 6 X + 20` is not primitive. -/
theorem fourXsqAddSixXAddTwenty_not_isPrimitive :
    ¬ fourXsqAddSixXAddTwenty.IsPrimitive := sorry

/-- The factorization `4 X ^ 2 + 6 X + 20 = C 2 * (2 X ^ 2 + 3 X + 10)`. -/
theorem fourXsqAddSixXAddTwenty_eq_two_mul :
    fourXsqAddSixXAddTwenty = Polynomial.C (2 : ℤ) * twoXsqAddThreeXAddTen := sorry

/-- The integer polynomial `2 X ^ 2 + 3 X + 10` is primitive. -/
theorem twoXsqAddThreeXAddTen_isPrimitive :
    twoXsqAddThreeXAddTen.IsPrimitive := sorry

end ReasLib.Polynomial
