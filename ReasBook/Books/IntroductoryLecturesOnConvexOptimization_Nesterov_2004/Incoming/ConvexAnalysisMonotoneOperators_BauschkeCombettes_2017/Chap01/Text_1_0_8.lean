/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@4885723414c12d37f87f501b8d8b3115b62742f8:README.md (formalization Contributors column).
-/

import Mathlib
import ReasLib.Set.Graph

universe u v

/- ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017:Chap01/Text_1_0_8.lean
Text 1.0.8: a set-valued operator from `X` to `Y` is canonically just a map
`X → Set Y`.
-/
#check (_root_.SetValuedOperator : Type u → Type v → Type (max u v))

#check (_root_.SetValuedOperator.graph :
  {X : Type u} → {Y : Type v} → SetValuedOperator X Y → SetRel X Y)

#check (_root_.SetValuedOperator.mem_graph :
  ∀ {X : Type u} {Y : Type v} (A : SetValuedOperator X Y) (x : X) (y : Y),
    (x, y) ∈ A.graph ↔ y ∈ A x)

namespace SetValuedOperator

variable {X : Type u} {Y : Type v}

prefix:100 "gra " => SetValuedOperator.graph

/-- Compatibility form of `mem_graph` using the original `_iff` suffix. -/
theorem mem_graph_iff (A : SetValuedOperator X Y) (x : X) (u : Y) :
    (x, u) ∈ A.graph ↔ u ∈ A x :=
  mem_graph A x u

end SetValuedOperator
