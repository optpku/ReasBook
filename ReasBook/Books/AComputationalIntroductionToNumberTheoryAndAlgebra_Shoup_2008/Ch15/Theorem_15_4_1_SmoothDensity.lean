/-
Authors: Yankun Wang
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Smoothness density vocabulary

The real-valued quantities appearing in the smoothness density estimate of Theorem 15.4.1: the
ratio `u x = log x / log (y x)`, its scale `u log u`, and the main term `x · exp(-(u log u))`.
These are primitive, theorem-independent definitions reused by later `Ch15` estimates.
-/

public section

namespace Ch15

/-- The source's quantity `u x = log x / log (y x)`, where `y x` is the smoothness bound. -/
noncomputable def smoothDensityRatio (y : ℝ → ℝ) (x : ℝ) : ℝ := Real.log x / Real.log (y x)

/-- Defining equation of `smoothDensityRatio`. -/
theorem smoothDensityRatio_apply (y : ℝ → ℝ) (x : ℝ) :
    smoothDensityRatio y x = Real.log x / Real.log (y x) :=
  sorry

/-- The source's exponent scale `u log u` for `u = log x / log (y x)`. -/
noncomputable def smoothDensityExponent (y : ℝ → ℝ) (x : ℝ) : ℝ :=
  smoothDensityRatio y x * Real.log (smoothDensityRatio y x)

/-- Defining equation of `smoothDensityExponent`. -/
theorem smoothDensityExponent_apply (y : ℝ → ℝ) (x : ℝ) :
    smoothDensityExponent y x = smoothDensityRatio y x * Real.log (smoothDensityRatio y x) :=
  sorry

/-- The main term `x · exp(-(u log u))` of the displayed estimate, for
`u = log x / log (y x)`. -/
noncomputable def smoothDensityMainTerm (y : ℝ → ℝ) (x : ℝ) : ℝ :=
  x * Real.exp (-(smoothDensityExponent y x))

/-- Defining equation of `smoothDensityMainTerm`. -/
theorem smoothDensityMainTerm_apply (y : ℝ → ℝ) (x : ℝ) :
    smoothDensityMainTerm y x = x * Real.exp (-(smoothDensityExponent y x)) :=
  sorry

end Ch15

end
