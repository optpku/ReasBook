/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap29.Example_29_43

open ERealFunction
open scoped InnerProductSpace

universe u

section

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable (C : Set H)
variable (hC_nonempty : C.Nonempty) (hC_closed : IsClosed C) (hC_convex : Convex ℝ C)

local notation "P_C" =>
  P[C, isChebyshev_of_nonempty_isClosed_convex hC_nonempty hC_closed hC_convex]

/-- Example 29.44: if `C` is a nonempty closed convex subset of a real Hilbert space, then the
subgradient projector onto `C` associated with `(d_C, 0)` is the metric projection `P_C`. -/
theorem distanceSubgradientProjector_eq_metricProjection :
    distancePowerSubgradientProjector C 1 hC_nonempty hC_closed hC_convex =
      P_C := by
  simpa using
    distancePowerSubgradientProjector_eq_affine_projection
      C 1 hC_nonempty hC_closed hC_convex (by norm_num)

end
