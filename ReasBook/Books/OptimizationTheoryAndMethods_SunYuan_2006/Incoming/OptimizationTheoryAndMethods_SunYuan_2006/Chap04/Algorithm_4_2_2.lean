/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter04.Algorithm_4_2_2
import Mathlib.Tactic.Recall

-- S-016-L205
recall _root_.PeriodicRestartFRConjugateGradientMethod.nonterminalStepSpec {n r : ℕ}
    {f : ConjugateGradientPoint n → ℝ}
    (A : PeriodicRestartFRConjugateGradientMethod n r f) {t : ℕ}
    (hNotStopped : A.ε < ‖(A t).g‖) :
    IsExactLineSearchStepOnNonnegativeRay f (A t).x (A t).d (A.α t) ∧
      (A (t + 1)).x = (A t).x + A.α t • (A t).d ∧
      HasGradientAt f (A (t + 1)).g (A (t + 1)).x ∧
      ((A.terminatedAt (t + 1) ∧
          (A (t + 1)).iteration = (A t).iteration + 1) ∨
        (A.ε < ‖(A (t + 1)).g‖ ∧
          (A t).iteration + 1 = r ∧
          RestartFRRestartStep (A (t + 1))) ∨
        (A.ε < ‖(A (t + 1)).g‖ ∧
          (A t).iteration + 1 ≠ r ∧
          0 < dotProduct
            (restartFRCandidateDirection
              (A t).g (A (t + 1)).g (A t).d)
            (A (t + 1)).g ∧
          RestartFRRestartStep (A (t + 1))) ∨
        (A.ε < ‖(A (t + 1)).g‖ ∧
          (A t).iteration + 1 ≠ r ∧
          dotProduct
            (restartFRCandidateDirection
              (A t).g (A (t + 1)).g (A t).d)
            (A (t + 1)).g ≤ 0 ∧
          RestartFRContinueStep (A t) (A (t + 1))))
