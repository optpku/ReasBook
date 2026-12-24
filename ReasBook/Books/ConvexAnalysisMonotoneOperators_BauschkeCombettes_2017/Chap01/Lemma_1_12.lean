/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import Mathlib

universe u

/-- Lemma 1.12: a compact subset of a Hausdorff topological space is closed. -/
theorem isClosed_of_isCompact
    {X : Type u} [TopologicalSpace X] [T2Space X] {C : Set X} :
    IsCompact C → IsClosed C :=
  IsCompact.isClosed
