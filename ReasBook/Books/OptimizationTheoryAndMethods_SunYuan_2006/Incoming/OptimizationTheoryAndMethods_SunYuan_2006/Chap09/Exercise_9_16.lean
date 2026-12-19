/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter09.Exercise_9_16

namespace ConvexQuadraticPrimalDualInteriorPointFramework

variable {n m : ℕ}

/-- The state sequence of a convex-quadratic primal-dual interior-point run, indexed by the
iteration number. -/
def stateSequence
    {P : ConvexQuadraticProgram n m}
    (F : ConvexQuadraticPrimalDualInteriorPointFramework P) : ℕ → PrimalDual.State n m :=
  F.state

/-- Evaluating the state sequence at `k` returns the convex-quadratic run's state at
iteration `k`. -/
@[simp] theorem stateSequence_apply
    {P : ConvexQuadraticProgram n m}
    (F : ConvexQuadraticPrimalDualInteriorPointFramework P) (k : ℕ) :
    F.stateSequence k = F.state k :=
  rfl

end ConvexQuadraticPrimalDualInteriorPointFramework
