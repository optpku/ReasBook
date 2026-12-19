/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter13.Corollary_13_6_5
import Mathlib.Tactic.Recall

noncomputable section
open scoped Matrix Matrix.Norms.L2Operator PowellYuan1364
section
variable {m n : ℕ}

-- S-101-L122
recall _root_.powellYuanPredictedReductionLowerBound_of_smallConstraintResidual (method : @PowellYuanTrustRegionMethod.PredictedReductionRun m n)
    (hLowerBoundContext :
      PowellYuanTrustRegionMethod.HasCorollary1365LowerBoundContext
        method.toPowellYuanTrustRegionMethod) :
    ∃ delta3 delta4 : ℝ,
      0 < delta3 ∧
        0 < delta4 ∧
          ∀ k : ℕ, 1 ≤ k →
            ¬ method.terminatedAt k →
            ‖method.constraintResidual k‖ ≤ delta3 * method.radius k →
              (method.sigmaCandidate k / 2 : ℝ) *
                  powellYuanSigmaUpdateDenominator
                    (method.constraintResidual k)
                    (method.constraintJacobian k)
                    (method.direction k) +
                delta4 * method.radius k ≤
                  method.predictedReductionCandidate k

end
end
