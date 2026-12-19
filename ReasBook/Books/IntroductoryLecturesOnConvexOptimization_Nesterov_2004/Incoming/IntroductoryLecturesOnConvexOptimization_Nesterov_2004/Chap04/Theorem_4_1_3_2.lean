/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Theorem_4_1_3_1
import ReasLib.Optimization.Algorithms.RegularizedNewton.Decrement

universe u

#check (@_root_.cubicRegularization_lambda_succ_le_one_add_delta_mul :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
    ∀ (L : ℝ) (f : E → ℝ) {stepMap : ℝ → E → E}
      (method : RelaxedRegularizedNewtonIteration stepMap L)
      (_ : method.HasCubicRegularizationHypotheses f) (k : ℕ),
      hessianLeastEigenvalue f (method (k + 1)) ≤
        (1 + cubicRegularizationDelta f (method k) L) * hessianLeastEigenvalue f (method k))

#check (@_root_.RelaxedRegularizedNewtonIteration.hessianLeastEigenvalue_partialProduct_bounds :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
    ∀ (L : ℝ) (f : E → ℝ) {stepMap : ℝ → E → E}
      (method : RelaxedRegularizedNewtonIteration stepMap L)
      (_ : method.HasCubicRegularizationHypotheses f) (k : ℕ),
      (Finset.prod (Finset.range k) fun i ↦ 1 - cubicRegularizationDelta f (method i) L) *
          hessianLeastEigenvalue f (method 0) ≤ hessianLeastEigenvalue f (method k) ∧
        hessianLeastEigenvalue f (method k) ≤
          (Finset.prod (Finset.range k) fun i ↦ 1 + cubicRegularizationDelta f (method i) L) *
            hessianLeastEigenvalue f (method 0))

#check (@_root_.RelaxedRegularizedNewtonIteration.tsum_delta_le_three_quarters :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
    ∀ (L : ℝ) (f : E → ℝ) {stepMap : ℝ → E → E}
      (method : RelaxedRegularizedNewtonIteration stepMap L)
      (_ : method.HasCubicRegularizationHypotheses f),
      (∑' k, cubicRegularizationDelta f (method k) L) ≤ (3 / 4 : ℝ))

#check (@_root_.RelaxedRegularizedNewtonIteration.partialProduct_one_add_delta_le_exp :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
    ∀ (L : ℝ) (f : E → ℝ) {stepMap : ℝ → E → E}
      (method : RelaxedRegularizedNewtonIteration stepMap L)
      (_ : method.HasCubicRegularizationHypotheses f) (k : ℕ),
      (Finset.prod (Finset.range k) fun i ↦ 1 + cubicRegularizationDelta f (method i) L) ≤
        Real.exp (3 / 4 : ℝ))

#check (@_root_.RelaxedRegularizedNewtonIteration.exp_le_partialProduct_one_sub_delta :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
    ∀ (L : ℝ) (f : E → ℝ) {stepMap : ℝ → E → E}
      (method : RelaxedRegularizedNewtonIteration stepMap L)
      (_ : method.HasCubicRegularizationHypotheses f) (k : ℕ),
      Real.exp (-1 : ℝ) ≤
        (Finset.prod (Finset.range k) fun i ↦ 1 - cubicRegularizationDelta f (method i) L))

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap04/Theorem_4_1_3_2.lean
The least Hessian eigenvalue along the relaxed cubic-regularization iterates has uniform
lower and upper bounds relative to its initial value. The supporting statements give the
upper step estimate, finite-product bounds, and the cumulative decrement bound. -/
#check (@_root_.cubicRegularization_hessianLeastEigenvalue_bounds :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
    ∀ (L : ℝ) (f : E → ℝ) {stepMap : ℝ → E → E}
      (method : RelaxedRegularizedNewtonIteration stepMap L)
      (_ : method.HasCubicRegularizationHypotheses f) (k : ℕ),
      Real.exp (-1 : ℝ) * hessianLeastEigenvalue f (method 0) ≤ hessianLeastEigenvalue f (method k) ∧
        hessianLeastEigenvalue f (method k) ≤ Real.exp (3 / 4 : ℝ) * hessianLeastEigenvalue f (method 0))
