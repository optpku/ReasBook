/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Definition_1_4_16
import ReasLib.Analysis.Optimization.CubicRegularization

open scoped Gradient CubicRegularizationLocalOptimalityMeasure

universe u

notation (name := legacyCubicRegularizationCurvatureBound)
  "scaledNegLeastHessianEigenvalue_le_cubicRegularizationLocalOptimalityMeasure" =>
    _root_.scaledNegLeastEigenvalue_le_cubicRegularizationLocalOptimalityMeasure

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap04/Definition_4_1_4.lean
Definition 4.1.4 defines the cubic-regularization local optimality measure `μ_M(x)`.
For an objective `f` on a finite-dimensional real inner-product space and parameters `L`
and `M`, it takes the larger of the square root of the scaled gradient norm and the scaled
negative curvature term. The curvature term uses the infimum of the real spectrum of the
intrinsic Hessian, written `λ_min(∇² f x)` when the Hessian is represented by a
self-adjoint matrix in positive dimension. With `f` and `L` fixed, `μ[f; L; M](x)` is
the textbook's `μ_M(x)`. -/
#check (_root_.cubicRegularizationLocalOptimalityMeasure :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
    (f : E → ℝ) → (L M : ℝ) → (x : E) → ℝ)

#check (_root_.cubicRegularizationLocalOptimalityMeasure_eq_max :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (f : E → ℝ) (L M : ℝ) (x : E),
    μ[f; L; M](x) =
      max (Real.sqrt ((2 / (L + M)) * ‖∇ f x‖))
        (-(2 / (2 * L + M)) * sInf (spectrum ℝ (hessian f x))))

#check (_root_.sqrt_scaledGradientNorm_le_cubicRegularizationLocalOptimalityMeasure :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (f : E → ℝ) (L M : ℝ) (x : E),
    Real.sqrt ((2 / (L + M)) * ‖∇ f x‖) ≤ μ[f; L; M](x))

#check (_root_.scaledNegLeastEigenvalue_le_cubicRegularizationLocalOptimalityMeasure :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (f : E → ℝ) (L M : ℝ) (x : E),
    -(2 / (2 * L + M)) * sInf (spectrum ℝ (hessian f x)) ≤ μ[f; L; M](x))
