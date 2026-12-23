/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import ReasLib.Analysis.Normed.PrimalInner
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! The intrinsic Hilbert space on a positive-definite primal carrier. -/

namespace PrimalHilbert

open LinearMap (BilinForm)
open LinearMap.BilinForm

attribute [scoped instance] LinearMap.BilinForm.primalInnerProductSpace

variable {E : Type*} [AddCommGroup E] [Module ℝ E] (B : BilinForm ℝ E)

scoped instance [FiniteDimensional ℝ E] : FiniteDimensional ℝ (PrimalSpace B) :=
  inferInstanceAs (FiniteDimensional ℝ E)

scoped instance [Fact B.toQuadraticMap.PosDef] [FiniteDimensional ℝ E] :
    CompleteSpace (PrimalSpace B) :=
  FiniteDimensional.complete ℝ (PrimalSpace B)

end PrimalHilbert
