/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import SunYuanOptimizationTheoryMethods.Chapter11.Definition_11_2_extra_1
import ReasLib.Optimization.EqualityConstrained.GeneralizedReducedGradient.Method

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap11/Algorithm_11_3_1.lean
Algorithm 11.3.1 specifies an explicit split-coordinate generalized reduced-gradient method.
It records the slice linearization of Step 2, the Step 3 stopping test, the Step 4 nonbasic
trial and Step 5 feasibility restoration, dyadic backtracking in Step 6, and strict objective
decrease in Step 7. The run views retain the data and laws used for convergence analysis.
-/
#check (_root_.GeneralizedReducedGradientMethod : {basicDim nonbasicDim : ℕ} → Type)

#check (_root_.GeneralizedReducedGradientMethod.toRun :
  ∀ {basicDim nonbasicDim : ℕ},
    GeneralizedReducedGradientMethod (basicDim := basicDim) (nonbasicDim := nonbasicDim) →
      GeneralizedReducedGradientRun (basicDim := basicDim) (nonbasicDim := nonbasicDim))
#check (_root_.GeneralizedReducedGradientMethod.toAcceptedStepRun :
  ∀ {basicDim nonbasicDim : ℕ},
    GeneralizedReducedGradientMethod (basicDim := basicDim) (nonbasicDim := nonbasicDim) →
      GeneralizedReducedGradientAcceptedStepRun (basicDim := basicDim) (nonbasicDim := nonbasicDim))
#check (_root_.generalizedReducedGradientFirstResidualAcceptedCorrectionAux :
  ∀ {basicDim nonbasicDim : ℕ},
    ((EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim)) →
      EuclideanSpace ℝ (Fin basicDim)) →
    ℝ →
    ((EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim)) →
      Matrix (Fin basicDim) (Fin basicDim) ℝ) →
    ((EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim)) →
      EuclideanSpace ℝ (Fin nonbasicDim)) →
    ((EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim)) → ℝ) →
    (EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim)) →
    ℕ → ℕ → ℕ → Option ℕ)
