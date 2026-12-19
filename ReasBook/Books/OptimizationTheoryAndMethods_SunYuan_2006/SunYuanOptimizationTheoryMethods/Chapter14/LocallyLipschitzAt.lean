/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Data.Real.Basic
import Mathlib.Topology.MetricSpace.Lipschitz
import ReasLib.Analysis.MetricSpace.Lipschitz

noncomputable section

section

universe u v

variable {X : Type u} {Y : Type v}
variable [PseudoMetricSpace X] [PseudoMetricSpace Y]

#check @_root_.LocallyLipschitzAt

/-- `LocallyLipschitzAt F x` is proposition-valued. -/
instance locallyLipschitzAt_subsingleton (F : X → Y) (x : X) :
    Subsingleton (LocallyLipschitzAt F x) := inferInstance

#check @_root_.locallyLipschitzAt_iff

#check @_root_.locallyLipschitzAt_of_closedBall

end
