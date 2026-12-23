/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter02.Algorithm_2_2_1
import ReasLib.Optimization.LineSearch.Run

noncomputable section

namespace GeneralUnconstrainedOptimizationMethod

variable {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}

/-- Present a library run with the iterate coercion and stopping test of Algorithm 2.2.1. -/
def ofRun (A : LineSearch.Run f) : GeneralUnconstrainedOptimizationMethod n f :=
  ⟨A.ε, A.x0, A.x, A.g, A.d, A.α, A.epsilon_nonneg, A.x_zero, A.hasGradientAt,
    A.descentDirection, A.exactLineSearch, A.update⟩

/-- Forget the chapter-specific coercion without changing any data or step conditions. -/
def toRun (A : GeneralUnconstrainedOptimizationMethod n f) : LineSearch.Run f :=
  ⟨A.ε, A.x0, A.x, A.g, A.d, A.α, A.epsilon_nonneg, A.x_zero, A.hasGradientAt,
    A.descentDirection, A.exactLineSearch, A.update⟩

@[simp] theorem ofRun_toRun (A : GeneralUnconstrainedOptimizationMethod n f) :
    ofRun A.toRun = A := rfl

@[simp] theorem toRun_ofRun (A : LineSearch.Run f) : (ofRun A).toRun = A := rfl

end GeneralUnconstrainedOptimizationMethod
