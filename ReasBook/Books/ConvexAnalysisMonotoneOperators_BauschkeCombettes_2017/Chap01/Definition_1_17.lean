/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import Mathlib
import Mathlib.Tactic.Recall

/- Definition 1.17: continuity of a map `f : X → Y` at a point `x : X` is formalized by the
canonical predicate `ContinuousAt f x`; global continuity is formalized by `Continuous f`. -/
recall ContinuousAt

/- Companion recall: global continuity of a map between topological spaces is formalized by the
canonical predicate `Continuous f`. -/
recall Continuous
