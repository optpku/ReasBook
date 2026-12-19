/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Order.Filter.ENNReal
import Mathlib.Order.LiminfLimsup
import Mathlib.Order.Filter.AtTopBot.Basic
import SunYuanOptimizationTheoryMethods.Chapter02.Definition_2_2_extra_1
import SunYuanOptimizationTheoryMethods.Chapter02.Theorem_2_2_2
import SunYuanOptimizationTheoryMethods.Chapter02.Theorem_2_5_8
import SunYuanOptimizationTheoryMethods.Chapter11.Algorithm_11_2_1
import SunYuanOptimizationTheoryMethods.Chapter11.Definition_11_2_extra_1

noncomputable section

section Chapter11Theorem1122

variable {basicDim nonbasicDim : ℕ}

namespace VariableEliminationMethod

/-- The active Step 4 rays admit a uniform first-order-plus-quadratic upper model for the
reduced objective. For the abstract owner `VariableEliminationMethod`, this packages the smooth
elimination-map regularity that the source theorem uses implicitly through the equality
constraints. -/
def hasUniformReducedObjectiveQuadraticUpperModel
    (method : @_root_.VariableEliminationMethod basicDim nonbasicDim) : Prop :=
  ∃ M ∈ Set.Ioi (0 : ℝ),
    ∀ i, 1 ≤ i + 1 → method.active (i + 2) →
      ∀ β, 0 ≤ β →
        method.reducedObjective
            ((method.iterate (i + 1)).2 + β • method.direction (i + 1)) ≤
          method.reducedObjective ((method.iterate (i + 1)).2) +
            β * inner ℝ (method.direction (i + 1)) (method.reducedGradient (i + 1)) +
            (M / 2) * ‖β • method.direction (i + 1)‖ ^ (2 : ℕ)

end VariableEliminationMethod

end Chapter11Theorem1122
