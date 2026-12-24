/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import Mathlib
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap01.Text_1_0_8

universe u v

namespace SetValuedOperator

variable {X : Type u} {Y : Type v}

/-- Text 1.0.10: The domain of a set-valued operator `A` is the set of points `x` for which
`A x` is nonempty. -/
def dom (A : SetValuedOperator X Y) : Set X := { x | (A x).Nonempty }

/-- The range of a set-valued operator `A` is the union of all of its value sets. -/
def range (A : SetValuedOperator X Y) : Set Y := ⋃ x, A x

/-- A point belongs to the domain exactly when the corresponding value set is nonempty. -/
theorem mem_dom_iff (A : SetValuedOperator X Y) (x : X) :
    x ∈ A.dom ↔ (A x).Nonempty := by
  rfl

/-- A point belongs to the range exactly when it lies in the value set `A x` for some `x`. -/
theorem mem_range_iff (A : SetValuedOperator X Y) (y : Y) :
    y ∈ A.range ↔ ∃ x, y ∈ A x := by
  simp [range]

end SetValuedOperator
