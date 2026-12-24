/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap01.Definition_1_4
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap20.Definition_20_51

open scoped InnerProductSpace SetValuedOperator

universe u

namespace SetValuedOperator

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Definition 25.10: for a monotone set-valued operator `A`, `3*` monotonicity means
`dom A × range A` is contained in the effective domain of the Fitzpatrick function `F[A]`. -/
def IsThreeStarMonotone (A : SetValuedOperator H H) : Prop :=
  A.dom ×ˢ A.range ⊆ ERealFunction.dom (F[A])

/-- A `3*`-monotone operator satisfies the Fitzpatrick-domain inclusion
`dom A × range A ⊆ dom (F[A])`. -/
theorem IsThreeStarMonotone.subset_dom_fitzpatrickFunction
    {A : SetValuedOperator H H} (hA : A.IsThreeStarMonotone) :
    A.dom ×ˢ A.range ⊆ ERealFunction.dom (F[A]) :=
  hA

/-- Unfolding `IsThreeStarMonotone` gives the Fitzpatrick-domain characterization
`dom A × range A ⊆ dom (F[A])`. -/
theorem isThreeStarMonotone_iff (A : SetValuedOperator H H) :
    A.IsThreeStarMonotone ↔ A.dom ×ˢ A.range ⊆ ERealFunction.dom (F[A]) :=
  Iff.rfl

end SetValuedOperator
