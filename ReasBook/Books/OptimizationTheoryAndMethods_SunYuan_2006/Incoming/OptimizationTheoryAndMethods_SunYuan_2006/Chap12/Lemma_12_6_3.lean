/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter12.Lemma_12_6_3
import Mathlib.Tactic.Recall

noncomputable section
open Asymptotics Filter
section Chapter12Lemma1263
variable {Point Multiplier : Type*}
variable [NormedAddCommGroup Point] [InnerProductSpace ℝ Point] [CompleteSpace Point]
variable [NormedAddCommGroup Multiplier] [InnerProductSpace ℝ Multiplier]
  [CompleteSpace Multiplier]
section
variable
    (x : ℕ → Point)
    (xStar : Point)
    (g : ℕ → Point)
    (c : Point → Multiplier)
    (A : Point → Multiplier →L[ℝ] Point)
    (B : ℕ → Point →L[ℝ] Point)
    (d dHat : ℕ → Point)

-- S-089-L82
recall _root_.exists_eventually_norm_secondOrderCorrection_le_mul_sq_norm [FiniteDimensional ℝ Point]
    [FiniteDimensional ℝ Multiplier]
    (hConverge : secondOrderCorrectionIteratesConverge x xStar)
    (hAcont : ContinuousAt A xStar)
    (hFullColumnRank : secondOrderCorrectionJacobianHasFullColumnRankAt A xStar)
    (hUniformBounds : secondOrderCorrectionUniformModelBounds x A B)
    (hResidualQuadratic :
      IsBigO atTop (fun k ↦ ‖c (x k + d k)‖) (fun k ↦ ‖d k‖ ^ (2 : ℕ)))
    (hBaseStep :
      ∀ k : ℕ,
        isSqpSubproblemSolution (g k) (B k) (A (x k)) (c (x k)) (d k))
    (hCorrectionSolution :
      ∀ k : ℕ,
        IsSecondOrderCorrectionSubproblemSolution
          (g k) (d k) (B k) (A (x k)) (c (x k + d k)) (dHat k))
    (hCorrectionLeastNorm :
      ∀ k : ℕ, ∀ d' : Point,
        IsSecondOrderCorrectionSubproblemSolution
            (g k) (d k) (B k) (A (x k)) (c (x k + d k)) d' →
          ‖dHat k‖ ≤ ‖d'‖) :
    ∃ etaBar : ℝ,
      0 < etaBar ∧
        ∃ K : ℕ,
          ∀ ⦃k : ℕ⦄, K ≤ k → ‖dHat k‖ ≤ etaBar * ‖d k‖ ^ (2 : ℕ)

end
end Chapter12Lemma1263
end
