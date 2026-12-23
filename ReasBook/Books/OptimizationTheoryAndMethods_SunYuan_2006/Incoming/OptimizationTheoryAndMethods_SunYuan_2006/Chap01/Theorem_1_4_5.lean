/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter01.Theorem_1_4_4
import ReasLib.Analysis.Calculus.LocalExtr.SecondOrder

/- Chapter01 Theorem 1.4.5 (1) reuses the first-order necessary condition already recorded as
`gradient_eq_zero_of_isLocalMinOn` in Theorem 1.4.4. The extra `ContDiffOn ℝ 2 f D` hypothesis
belongs to the second-order context and is mathematically redundant for this clause, so no new
wrapper theorem is kept here. -/
#check (_root_.gradient_eq_zero_of_isLocalMinOn :
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (D : Set E) (f : E → ℝ) (xStar : E)
    (hD_open : IsOpen D) (hxStar : xStar ∈ D) (hdiff : DifferentiableAt ℝ f xStar)
    (hmin : IsLocalMinOn f D xStar), gradient f xStar = 0)

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap01/Theorem_1_4_5.lean
Theorem 1.4.5 (Second-Order Necessary Condition). If `f : D ⊆ ℝⁿ → ℝ` is twice continuously
differentiable on an open set `D` and `xStar ∈ D` is a local minimizer of `f` on `D`,
then the Hessian at `xStar` is positive semidefinite. The Fréchet calculus statement
gives the same quadratic-form inequality in every direction of a real normed space.
-/
#check (_root_.ReasLib.iteratedFDeriv_two_nonneg_of_isLocalMinOn :
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : Set E) (f : E → ℝ) (xStar : E)
    (hD_open : IsOpen D) (hxStar : xStar ∈ D) (hC2 : ContDiffOn ℝ 2 f D)
    (hmin : IsLocalMinOn f D xStar) (y : E), 0 ≤ (iteratedFDeriv ℝ 2 f xStar) ![y, y])
