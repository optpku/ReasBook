/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Definition_5_0_12
import ReasLib.Analysis.Convex.HessianLocalNormSlice

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap05/Lemma_5_1_3.lean:
Lemma 5.1.3. The associated univariate function from Definition 5.0.12 is the
restriction of the ambient reciprocal Hessian local-norm slice along the line
t ↦ x + t • h to parameters where the shifted point lies in the open domain and the
local norm is positive. For a C³ function on that domain, a uniform bound on the
absolute third directional derivative divided by twice the cube of the local norm
bounds the absolute within-derivative at each such parameter. -/
#check (_root_.abs_derivWithin_associatedUnivariateFunction_le :
    ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {dom : Set E} {f : E → ℝ} {x h : E}
    {Mf : NNReal} {t : ℝ},
    IsOpen dom →
    ContDiffOn ℝ 3 f dom →
    t ∈ associatedUnivariateFunctionDomain dom f x h →
    (∀ {s : ℝ}, s ∈ associatedUnivariateFunctionDomain dom f x h →
        |thirdDirectionalDerivative f (x + s • h) h| /
            (2 * ConvexAnalysis.hessianLocalNorm f (x + s • h) h ^ (3 : ℕ)) ≤ (Mf : ℝ)) →
    |derivWithin
        (directionalSlice (fun y ↦ 1 / ConvexAnalysis.hessianLocalNorm f y h) x h)
        (associatedUnivariateFunctionDomain dom f x h)
        t| ≤ (Mf : ℝ))

/- The exact derivative follows by identifying the derivative of the Hessian quadratic
form along the line with the third directional derivative and differentiating the reciprocal
square root on the positivity domain. -/
#check (_root_.associatedUnivariateFunction_hasDerivWithinAt :
    ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {dom : Set E} {f : E → ℝ} {x h : E}
    {t : ℝ},
    IsOpen dom →
    ContDiffOn ℝ 3 f dom →
    t ∈ associatedUnivariateFunctionDomain dom f x h →
    HasDerivWithinAt
      (directionalSlice (fun y ↦ 1 / ConvexAnalysis.hessianLocalNorm f y h) x h)
      (-(thirdDirectionalDerivative f (x + t • h) h /
          (2 * ConvexAnalysis.hessianLocalNorm f (x + t • h) h ^ (3 : ℕ))))
      (associatedUnivariateFunctionDomain dom f x h)
      t)
