/-
Authors: Yankun Wang
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The Theorem 10.4 exponent scale of §10.3.1

Shoup, §10.3.1, Theorem 10.4 and Remark 10.3.3 quote the single-round Miller–Rabin failure
probability bound in the form `γ(m, 1) ≤ exp[-(1 + o(1)) · L m]` with the scale
`L m = log m · log(log(log m)) / log(log m)`. This module owns that scale, so that the remark of
this section and the following remarks can share it without importing the item APIs.
-/

@[expose] public section

namespace Ch10

/-- `L m = log m · log log log m / log log m`, the exponent scale
`log m · log(log(log m)) / log(log m)` appearing in the Theorem 10.4 bound for `γ(m, 1)`. -/
noncomputable def theoremTenFourScale (m : ℕ) : ℝ :=
  Real.log m * Real.log (Real.log (Real.log m)) / Real.log (Real.log m)

end Ch10
