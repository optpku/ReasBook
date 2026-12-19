/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter01.Definition_1_4_7
import SunYuanOptimizationTheoryMethods.Chapter02.Definition_2_1_extra_1
import SunYuanOptimizationTheoryMethods.Chapter02.Definition_2_5_extra_2
import SunYuanOptimizationTheoryMethods.Chapter02.Definition_2_5_extra_3
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import ReasLib.Optimization.LineSearch.Inexact

section

variable {Point : Type*} [NormedAddCommGroup Point] [InnerProductSpace ℝ Point]

-- Domain sampling:
-- * source-facing: the Step-3 acceptance alternative and the iterate/update data of
--   Algorithm 2.5.3;
-- * core/canonical: the chapter owners `HasGradientVectorAt`, `LineSearch.profile`,
--   `GoldsteinCondition`, `WolfePowellParameters`, and the mathlib gradient owner `∇`;
-- * bridge/view: `inexactLineSearchAcceptance_iff`, which expands the canonical Step-3 owner
--   back to the textbook inequalities on `f (xk + αk • dk)`.

#check @_root_.InexactLineSearchAcceptance

#check @_root_.inexactLineSearchAcceptance_iff

end

section

variable {Point : Type*} [NormedAddCommGroup Point] [InnerProductSpace ℝ Point]
variable {f : Point → ℝ}

/-- Chapter02 Algorithm 2.5.3 reuses the Chapter 1 gradient-vector owner
`HasGradientVectorAt`; on a complete inner-product space this is exactly mathlib's
`HasGradientAt`. -/
theorem hasGradientVectorAt_iff_hasGradientAt
    [CompleteSpace Point]
    {g x : Point} :
    HasGradientVectorAt f g x ↔ HasGradientAt f g x := by
  simpa using
    (hasGradientAt_iff_hasGradientVectorAt :
      HasGradientAt f g x ↔ HasGradientVectorAt f g x).symm

#check @_root_.InexactLineSearchMethod

/-- An inexact line-search method can be used as its sequence of iterates. -/
instance {g : Point → Point} : CoeFun (InexactLineSearchMethod f g) (fun _ ↦ ℕ → Point) where
  coe A := A.x

namespace InexactLineSearchMethod

#check @_root_.InexactLineSearchMethod.coe_apply

#check @_root_.InexactLineSearchMethod.terminatedAt

#check @_root_.InexactLineSearchMethod.terminatedAt_iff

#check @_root_.InexactLineSearchMethod.step

#check @_root_.InexactLineSearchMethod.stepSpec

end InexactLineSearchMethod

end
