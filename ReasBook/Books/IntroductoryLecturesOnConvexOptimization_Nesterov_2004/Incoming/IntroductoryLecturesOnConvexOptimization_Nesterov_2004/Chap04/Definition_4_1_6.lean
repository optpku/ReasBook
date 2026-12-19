/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Definition_1_4_16
import ReasLib.Analysis.Matrix.Spectrum.Extrema
import ReasLib.Analysis.Calculus.Gradient.Hessian.Spectrum
import ReasLib.Analysis.Optimization.CubicRegularization

open scoped Gradient

universe u

notation:max "λ_min(" H:max ")" => Matrix.leastEigenvalue H
notation:max "λ_max(" H:max ")" => Matrix.greatestEigenvalue H

scoped[Gradient] notation:max "λ_min(" "∇²" f:max x:max ")" => hessianLeastEigenvalue f x

#check (_root_.Matrix.leastEigenvalue :
  {n : Type u} → [Fintype n] → [DecidableEq n] → Matrix n n ℝ → ℝ)
#check (_root_.Matrix.greatestEigenvalue :
  {n : Type u} → [Fintype n] → [DecidableEq n] → Matrix n n ℝ → ℝ)
#check (_root_.hessianLeastEigenvalue :
  {E : Type u} → [NormedAddCommGroup E] → [InnerProductSpace ℝ E] →
    [FiniteDimensional ℝ E] → (E → ℝ) → E → ℝ)

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap04/Definition_4_1_6.lean
Definition 4.1.6. For a twice continuously differentiable real objective `f`, a positive
scalar `L`, and an iterate `x_k`, the cubic-regularization decrement `δ_k` is
`L * ‖∇ f(x_k)‖ / λ_min(∇²f(x_k))^2`. The Hessian spectral infimum can also be
computed from the standard-basis Hessian matrix on Euclidean space. -/
#check (_root_.cubicRegularizationDelta :
  {E : Type u} → [NormedAddCommGroup E] → [InnerProductSpace ℝ E] →
    [FiniteDimensional ℝ E] → (E → ℝ) → E → ℝ → ℝ)

#check (_root_.cubicRegularizationDelta_def :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (f : E → ℝ) (xk : E) (L : ℝ),
    cubicRegularizationDelta f xk L = L * ‖∇ f xk‖ / (λ_min(∇² f xk)) ^ 2)

#check (_root_.hessianLeastEigenvalue_eq_sInf_spectrum_hessianMatrix :
  ∀ {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)),
    λ_min(∇² f x) = sInf (spectrum ℝ (Nesterov.hessianMatrix f x)))
