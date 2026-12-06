/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch15.Proposition_15_5_2_SieveCost
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Quadratic sieve running-time exponents (Proposition 15.5.3 foundation)

Shoup, §15.4.2 *The quadratic sieve algorithm*. The sieving step costs
`exp[(1 + o(1))(1/4 (log n / log y) log log n + log y)]` and Gaussian elimination costs
`exp[(3 + o(1)) log y]`, so the total running time is bounded by
`exp[(1 + o(1)) max{1/4 (log n / log y) log log n + log y, 3 log y}]`.

This module owns the reusable exponent vocabulary: the sieving term `Ch15.sieveExponent`, the
Gaussian elimination term `Ch15.eliminationExponent`, their maximum `Ch15.totalExponent`, and the
optimizer data `Ch15.sieveConstant`, `Ch15.optimalSmoothnessLog`, `Ch15.optimalY`, and the
sparse-stage-2 vocabulary `Ch15.sparseEliminationExponent`, `Ch15.sparseTotalExponent`,
`Ch15.sparseOptimalY`. The
source-facing statements are in `Ch15/Proposition_15_5_3.lean`.
-/

@[expose] public section

namespace Ch15

/-- The sieving term `S₁ = 1/4 (log n / log y) log log n + log y` of the quadratic-sieve
exponent. -/
noncomputable def sieveExponent (n y : ℝ) : ℝ :=
  (1 / 4) * (Real.log n / Real.log y) * Real.log (Real.log n) + Real.log y

/-- Defining equation of `sieveExponent`. -/
theorem sieveExponent_def (n y : ℝ) :
    sieveExponent n y = (1 / 4) * (Real.log n / Real.log y) * Real.log (Real.log n) + Real.log y :=
  sorry

/-- The Gaussian elimination term `S₂ = 3 log y` of the quadratic-sieve exponent. -/
noncomputable def eliminationExponent (y : ℝ) : ℝ := 3 * Real.log y

/-- Defining equation of `eliminationExponent`. -/
theorem eliminationExponent_def (y : ℝ) : eliminationExponent y = 3 * Real.log y :=
  sorry

/-- The quadratic sieve exponent `max{S₁, S₂} = max{1/4 (log n / log y) log log n + log y,
3 log y}`, the exponent of the total running-time bound of Proposition 15.5.3. -/
noncomputable def totalExponent (n y : ℝ) : ℝ := max (sieveExponent n y) (eliminationExponent y)

/-- Defining equation of `totalExponent`. -/
theorem totalExponent_def (n y : ℝ) :
    totalExponent n y = max (sieveExponent n y) (eliminationExponent y) :=
  sorry

/-- The constant `A = (1/4) log n log log n` of the exponent optimization. -/
noncomputable def sieveConstant (n : ℝ) : ℝ := (1 / 4) * Real.log n * Real.log (Real.log n)

/-- Defining equation of `sieveConstant`. -/
theorem sieveConstant_def (n : ℝ) :
    sieveConstant n = (1 / 4) * Real.log n * Real.log (Real.log n) :=
  sorry

/-- The optimal smoothness logarithm `µ* = (A/2)^{1/2}`, the solution of `A/µ + µ = 3µ`. -/
noncomputable def optimalSmoothnessLog (n : ℝ) : ℝ := Real.sqrt (sieveConstant n / 2)

/-- Defining equation of `optimalSmoothnessLog`. -/
theorem optimalSmoothnessLog_def (n : ℝ) :
    optimalSmoothnessLog n = Real.sqrt (sieveConstant n / 2) :=
  sorry

/-- The source's optimal smoothness bound `y = exp[(1/(2√2))(log n log log n)^{1/2}]`. -/
noncomputable def optimalY (n : ℝ) : ℝ :=
  Real.exp ((1 / (2 * Real.sqrt 2)) * Real.sqrt (Real.log n * Real.log (Real.log n)))

/-- Defining equation of `optimalY`. -/
theorem optimalY_def (n : ℝ) :
    optimalY n =
      Real.exp ((1 / (2 * Real.sqrt 2)) * Real.sqrt (Real.log n * Real.log (Real.log n))) :=
  sorry

/-- The sparse-matrix elimination term `2 log y` of the quadratic-sieve exponent with the
sparse-matrix improvement of stage 2 (`exp[(2 + o(1)) log y]`). -/
noncomputable def sparseEliminationExponent (y : ℝ) : ℝ := 2 * Real.log y

/-- Defining equation of `sparseEliminationExponent`. -/
theorem sparseEliminationExponent_def (y : ℝ) : sparseEliminationExponent y = 2 * Real.log y :=
  sorry

/-- The quadratic-sieve exponent with the sparse stage 2,
`max{1/4 (log n / log y) log log n + log y, 2 log y}`. -/
noncomputable def sparseTotalExponent (n y : ℝ) : ℝ :=
  max (sieveExponent n y) (sparseEliminationExponent y)

/-- Defining equation of `sparseTotalExponent`. -/
theorem sparseTotalExponent_def (n y : ℝ) :
    sparseTotalExponent n y = max (sieveExponent n y) (sparseEliminationExponent y) :=
  sorry

/-- The source's smoothness bound for the sparse stage 2,
`y = exp[1/2 (log n log log n)^{1/2}]`. -/
noncomputable def sparseOptimalY (n : ℝ) : ℝ :=
  Real.exp ((1 / 2) * Real.sqrt (Real.log n * Real.log (Real.log n)))

/-- Defining equation of `sparseOptimalY`. -/
theorem sparseOptimalY_def (n : ℝ) :
    sparseOptimalY n = Real.exp ((1 / 2) * Real.sqrt (Real.log n * Real.log (Real.log n))) :=
  sorry

end Ch15

end
