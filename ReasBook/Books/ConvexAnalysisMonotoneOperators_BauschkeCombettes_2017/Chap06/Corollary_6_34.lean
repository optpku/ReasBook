/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import Mathlib
import Mathlib.Tactic.Recall

/- Corollary 6.34: the bipolar theorem for a nonempty closed convex cone in a real Hilbert space is
canonically formalized by `ProperCone.innerDual_innerDual`, stating that a proper cone equals its
double inner dual. -/
recall ProperCone.innerDual_innerDual
