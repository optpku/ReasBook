/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import Mathlib.Tactic.Recall
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap03.Example_3_23

/- Example 29.18 is exactly `projectionPoint_hyperplane_eq_explicit`: for
`C = innerProductLevelSet u η = {z | ⟪z, u⟫_ℝ = η}` and
`P_C = projectionPoint C (hyperplane_isChebyshev u η hu)`, one has
`P_C x = x + ((η - ⟪x, u⟫_ℝ) / ‖u‖ ^ 2) • u`. -/
recall projectionPoint_hyperplane_eq_explicit
