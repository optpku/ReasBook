/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import Mathlib

universe u

variable {X : Type u} [MetricSpace X] {C : Set X}

/-- Lemma 1.41: a compact subset of a metric space is closed and bounded. -/
theorem isClosed_and_isBounded_of_isCompact (hC : IsCompact C) :
    IsClosed C ∧ Bornology.IsBounded C := by
  exact ⟨hC.isClosed, hC.isBounded⟩
