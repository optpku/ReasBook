/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap06.Proposition_6_47

/- Example 27.10: after specializing Proposition 27.8 to the shifted half-squared norm, the
result is exactly the canonical projection/normal-cone criterion from Chapter 6. -/
#check eq_projectionPoint_iff_sub_mem_normalCone_of_nonempty_isClosed_convex
