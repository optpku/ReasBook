/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.NumberTheory.GeneralizedDigitCount

/-! # Digit widths for the quadratic arithmetic bound. -/

@[expose] public section

namespace Ch3

/-- The number of w-bit digits needed for an ell-bit operand, rounded up. -/
def digitCountAtWidth (ℓ w : ℕ) : ℕ :=
  (ℓ + (w - 1)) / w

/-- The square of the digit count, as a cost scale for schoolbook arithmetic. -/
def lenWidthDigitCost (ℓ w : ℕ) : ℕ :=
  digitCountAtWidth ℓ w ^ 2

end Ch3

end
