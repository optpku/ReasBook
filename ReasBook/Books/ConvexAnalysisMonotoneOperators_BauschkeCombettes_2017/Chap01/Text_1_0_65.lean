/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import Mathlib
import Mathlib.Tactic.Recall

universe u

/- Text 1.0.65: a topological space is metrizable when there exists a metric on the space whose
induced topology coincides with the given topology, formalized by the canonical predicate
`TopologicalSpace.MetrizableSpace`. -/
recall TopologicalSpace.MetrizableSpace (X : Type u) [TopologicalSpace X] : Prop
