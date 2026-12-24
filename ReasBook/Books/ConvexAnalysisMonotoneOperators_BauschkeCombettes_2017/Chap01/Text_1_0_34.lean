/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import Mathlib
import Mathlib.Tactic.Recall

universe u

/- Text 1.0.34: a topology on a type `X` is the canonical structure `TopologicalSpace X`,
encoding the empty set, the whole space, arbitrary unions, and finite intersections of open
sets; a topological space is therefore a type equipped with an instance of `TopologicalSpace X`,
and the associated notions of open and closed sets are `IsOpen` and `IsClosed`. -/
recall TopologicalSpace (X : Type u) : Type u

/- Open sets of a topological space are formalized by the predicate `IsOpen`. -/
recall IsOpen {X : Type u} [TopologicalSpace X] (s : Set X) : Prop

/- Closed sets of a topological space are formalized by the predicate `IsClosed`. -/
recall IsClosed {X : Type u} [TopologicalSpace X] (s : Set X) : Prop
