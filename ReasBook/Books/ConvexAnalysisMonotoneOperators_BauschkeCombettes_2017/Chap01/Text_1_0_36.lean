/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import Mathlib
import Mathlib.Tactic.Recall

universe u

/- Text 1.0.36: a base of a topology on `X` is formalized by the canonical predicate
`TopologicalSpace.IsTopologicalBasis B`, expressing that `B` is a family of open sets whose
members locally refine every neighborhood. -/
recall TopologicalSpace.IsTopologicalBasis {X : Type u} [TopologicalSpace X] (B : Set (Set X)) :
    Prop
