/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import Mathlib

/-- Text 1.0.50 (1): the real line with its usual metric topology is Hausdorff. -/
theorem real_t2Space : T2Space ℝ := inferInstance

/-- Text 1.0.50 (2): the real line with its usual topology is not compact. -/
theorem real_not_compact : ¬ CompactSpace ℝ := by
  simpa [not_compactSpace_iff] using (inferInstance : NoncompactSpace ℝ)
