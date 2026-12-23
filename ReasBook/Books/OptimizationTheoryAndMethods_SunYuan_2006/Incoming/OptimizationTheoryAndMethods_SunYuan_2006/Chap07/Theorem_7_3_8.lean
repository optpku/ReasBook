/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter07.Theorem_7_3_8
import Mathlib.Tactic.Recall

noncomputable section
open Filter Matrix
open scoped Matrix.Norms.L2Operator
section Chapter07Theorem738
variable {m n : ℕ}
section
variable {r : Point n → Residual m} {x : ℕ → Point n} {μ α : ℕ → ℝ} {mIndex : ℕ → ℕ}
variable {xStar : Point n}

-- S-059-L184
recall _root_.levenbergMarquardt_stepsize_eventually_eq_one (run : IsLevenbergMarquardtArmijoSequence r x μ α mIndex)
    (hResidualC2 : ContDiffAt ℝ 2 r xStar)
    (hStationary : IsStationaryPoint (nonlinearLeastSquaresObjective r) xStar)
    (hTendsto : Tendsto x atTop (nhds xStar))
    (hn : 0 < n)
    (hCorrectionSymm : (leastSquaresCorrectionMatrix r xStar).IsSymm)
    (hGram_smallest_pos :
      0 <
        (isHermitian_conjTranspose_mul_self (residualJacobianMatrix r xStar)).eigenvalues₀
          ⟨n - 1, by simpa using Nat.sub_lt hn (Nat.succ_pos 0)⟩)
    (hRate_lt_one : levenbergMarquardtLocalRateRatio r xStar hn hCorrectionSymm < 1)
    (hSigma_lt :
      run.σ < (1 - levenbergMarquardtLocalRateRatio r xStar hn hCorrectionSymm) / 2)
    (hMuTendsto : Tendsto μ atTop (nhds 0)) :
    ∃ N : ℕ, ∀ k ≥ N, α k = 1

-- S-059-L205
recall _root_.limsup_levenbergMarquardt_errorRatio_le (run : IsLevenbergMarquardtArmijoSequence r x μ α mIndex)
    (hResidualC2 : ContDiffAt ℝ 2 r xStar)
    (hStationary : IsStationaryPoint (nonlinearLeastSquaresObjective r) xStar)
    (hTendsto : Tendsto x atTop (nhds xStar))
    (hn : 0 < n)
    (hCorrectionSymm : (leastSquaresCorrectionMatrix r xStar).IsSymm)
    (hGram_smallest_pos :
      0 <
        (isHermitian_conjTranspose_mul_self (residualJacobianMatrix r xStar)).eigenvalues₀
          ⟨n - 1, by simpa using Nat.sub_lt hn (Nat.succ_pos 0)⟩)
    (hRate_lt_one : levenbergMarquardtLocalRateRatio r xStar hn hCorrectionSymm < 1)
    (hSigma_lt :
      run.σ < (1 - levenbergMarquardtLocalRateRatio r xStar hn hCorrectionSymm) / 2)
    (hMuTendsto : Tendsto μ atTop (nhds 0)) :
    limsup (fun k : ℕ ↦ ‖x (k + 1) - xStar‖ / ‖x k - xStar‖) atTop ≤
      levenbergMarquardtLocalRateRatio r xStar hn hCorrectionSymm

-- S-059-L225
recall _root_.levenbergMarquardt_limit_isStrictLocalMin (run : IsLevenbergMarquardtArmijoSequence r x μ α mIndex)
    (hResidualC2 : ContDiffAt ℝ 2 r xStar)
    (hStationary : IsStationaryPoint (nonlinearLeastSquaresObjective r) xStar)
    (hTendsto : Tendsto x atTop (nhds xStar))
    (hn : 0 < n)
    (hCorrectionSymm : (leastSquaresCorrectionMatrix r xStar).IsSymm)
    (hGram_smallest_pos :
      0 <
        (isHermitian_conjTranspose_mul_self (residualJacobianMatrix r xStar)).eigenvalues₀
          ⟨n - 1, by simpa using Nat.sub_lt hn (Nat.succ_pos 0)⟩)
    (hRate_lt_one : levenbergMarquardtLocalRateRatio r xStar hn hCorrectionSymm < 1)
    (hSigma_lt :
      run.σ < (1 - levenbergMarquardtLocalRateRatio r xStar hn hCorrectionSymm) / 2)
    (hMuTendsto : Tendsto μ atTop (nhds 0)) :
    IsStrictLocalMin (nonlinearLeastSquaresObjective r) xStar

end
end Chapter07Theorem738
end
