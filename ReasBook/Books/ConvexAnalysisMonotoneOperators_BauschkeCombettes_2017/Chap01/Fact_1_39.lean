/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import Mathlib

universe u

variable {X : Type u} [MetricSpace X]

/-- Fact 1.39: a subset of a metric space is compact if and only if it is sequentially compact. -/
-- Proof sketch: metric spaces are pseudometrizable, so this is the canonical mathlib theorem
-- `isCompact_iff_isSeqCompact` specialized to the subset `C`.
theorem isCompact_iff_isSeqCompact_of_metricSpace (C : Set X) :
    IsCompact C ↔ IsSeqCompact C := by
  simpa using (isCompact_iff_isSeqCompact : IsCompact C ↔ IsSeqCompact C)
