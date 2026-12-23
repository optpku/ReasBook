/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter07.Theorem_7_3_7
import Mathlib.Tactic.Recall

noncomputable section
open Filter Matrix
open scoped Topology
open scoped LeastSquares
section
variable {m n : ℕ}
namespace IsChapter7LevenbergMarquardtSequence
variable {m n : ℕ}

-- S-058-L124
recall _root_.IsChapter7LevenbergMarquardtSequence.tendsto_stationaryPoint_of_finite_sameValueStationaryPoints {m n : ℕ}
    (r : Point n → Residual m) (x : ℕ → Point n) (μ α : ℕ → ℝ) (mIndex : ℕ → ℕ)
    (run :
      IsScaledLevenbergMarquardtArmijoSequence
        (nonlinearLeastSquaresObjective r)
        (leastSquaresGradient r)
        (residualJacobianMatrix r)
        r
        (fun _ : Point n ↦ (1 : Matrix (Fin n) (Fin n) ℝ))
        x μ α mIndex)
    (hC1 : ContDiff ℝ 1 r)
    (hLevelClosed :
      ∀ xBar : Point n,
        IsClosed (initialSublevelSet (nonlinearLeastSquaresObjective r) xBar))
    (hLevelBounded :
      ∀ xBar : Point n,
        Bornology.IsBounded (initialSublevelSet (nonlinearLeastSquaresObjective r) xBar))
    (hSameValueFinite :
      ∀ c : ℝ,
        Set.Finite
          (levenbergMarquardtSameValueStationaryPoints (nonlinearLeastSquaresObjective r) c))
    (hGramPosDef :
      ∀ xStar : Point n, (gaussNewtonNormalMatrix r xStar).PosDef)
    (hMuBoundedAbove : ∃ M : ℝ, ∀ k : ℕ, μ k ≤ M) :
    ∃ xStar : Point n,
      Tendsto x atTop (nhds xStar) ∧
        IsStationaryPoint (nonlinearLeastSquaresObjective r) xStar

end IsChapter7LevenbergMarquardtSequence
end
end
