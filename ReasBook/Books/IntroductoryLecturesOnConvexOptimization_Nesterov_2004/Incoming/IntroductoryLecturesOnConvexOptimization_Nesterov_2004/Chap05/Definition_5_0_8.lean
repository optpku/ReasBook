/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Definition_1_4_16
import ReasLib.Analysis.Calculus.Gradient.Hessian.Matrix

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap05/Definition_5_0_8.lean
The textbook matrix `f'''(x)[u]` represents the directional derivative
`fderiv ℝ (hessian f) x u` in the standard orthonormal basis of real Euclidean space. -/
#check (_root_.ConvexAnalysis.hessianDerivMatrix :
  {n : ℕ} → (EuclideanSpace ℝ (Fin n) → ℝ) →
    EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)

#check (_root_.ConvexAnalysis.hessianDerivMatrix_apply :
  ∀ {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (x u : EuclideanSpace ℝ (Fin n))
    (i j : Fin n),
    _root_.ConvexAnalysis.hessianDerivMatrix f x u i j =
      inner ℝ (EuclideanSpace.basisFun (Fin n) ℝ i)
        (fderiv ℝ (_root_.hessian f) x u (EuclideanSpace.basisFun (Fin n) ℝ j)))

#check (_root_.ConvexAnalysis.hessianDerivMatrix_toEuclideanLin :
  ∀ {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (x u : EuclideanSpace ℝ (Fin n)),
    (_root_.ConvexAnalysis.hessianDerivMatrix f x u).toEuclideanLin =
      (fderiv ℝ (_root_.hessian f) x u).toLinearMap)
