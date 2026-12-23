/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Definition_5_4_7_11
import ReasLib.Analysis.InnerProductSpace.EuclideanSpace
import ReasLib.Analysis.Convex.Subdifferential.InnerProduct.CoordinatewiseMax
import ReasLib.Analysis.Convex.LogSumExp
import ReasLib.Analysis.Calculus.LogSumExp

open scoped BigOperators Gradient

universe v

#check (_root_.η : ∀ {ι : Type v} [Fintype ι],
  {μ : ℝ // 0 < μ} → EuclideanSpace ℝ ι → ℝ)
#check (_root_.eta_apply : ∀ {ι : Type v} [Fintype ι]
  (μ : {μ : ℝ // 0 < μ}) (u : EuclideanSpace ℝ ι),
    η μ u = (μ : ℝ) * Real.log (∑ j : ι, Real.exp (u j / (μ : ℝ))))

#check (_root_.coordinateMaximum : ∀ {m : ℕ} [NeZero m], EuclideanSpace ℝ (Fin m) → ℝ)
#check (_root_.coordinateMaximum_def : ∀ {m : ℕ} [NeZero m] (u : EuclideanSpace ℝ (Fin m)),
  coordinateMaximum u = Finset.univ.sup' Finset.univ_nonempty (fun j : Fin m ↦ u j))
#check (_root_.centeredByCoordinateMaximum : ∀ {m : ℕ} [NeZero m],
  EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
#check (_root_.centeredByCoordinateMaximum_apply :
  ∀ {m : ℕ} [NeZero m] (u : EuclideanSpace ℝ (Fin m)) (j : Fin m),
    centeredByCoordinateMaximum u j = u j - coordinateMaximum u)

section

variable {m : ℕ}

#check (_root_.EuclideanSpace.const : ℝ → EuclideanSpace ℝ (Fin m))
#check (_root_.EuclideanSpace.const_apply : ∀ (c : ℝ) (j : Fin m),
  EuclideanSpace.const c j = c)

end

#check (_root_.eta_sum_exp_pos : ∀ {m : ℕ} [NeZero m]
  (μ : {μ : ℝ // 0 < μ}) (x : EuclideanSpace ℝ (Fin m)),
    0 < ∑ j : Fin m, Real.exp (x j / (μ : ℝ)))
#check (_root_.eta_add_constant : ∀ {m : ℕ} [NeZero m]
  (μ : {μ : ℝ // 0 < μ}) (x : EuclideanSpace ℝ (Fin m)) (c : ℝ),
    η μ (x + EuclideanSpace.const c) = c + η μ x)
#check (_root_.centeredByCoordinateMaximum_add_coordinateMaximum :
  ∀ {m : ℕ} [NeZero m] (u : EuclideanSpace ℝ (Fin m)),
    centeredByCoordinateMaximum u + EuclideanSpace.const (coordinateMaximum u) = u)

#check (_root_.differentiableAt_eta : ∀ {m : ℕ} [NeZero m]
  (μ : {μ : ℝ // 0 < μ}) (x : EuclideanSpace ℝ (Fin m)), DifferentiableAt ℝ (η μ) x)
#check (_root_.gradient_eta_add_constant : ∀ {m : ℕ} [NeZero m]
  (μ : {μ : ℝ // 0 < μ}) (x : EuclideanSpace ℝ (Fin m)) (c : ℝ),
    ∇ (η μ) (x + EuclideanSpace.const c) = ∇ (η μ) x)

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap06/Proposition_6_23.lean
Proposition 6.23 (1): if `v` is obtained from `u` by subtracting the maximal coordinate
`coordinateMaximum u` from every component, then the log-sum-exp potential satisfies
`η(u) = coordinateMaximum u + η(v)`. -/
#check (_root_.eta_eq_coordinateMaximum_add_eta_centered : ∀ {m : ℕ} [NeZero m]
  (μ : {μ : ℝ // 0 < μ}) (u : EuclideanSpace ℝ (Fin m)),
    η μ u = coordinateMaximum u + η μ (centeredByCoordinateMaximum u))

/- Proposition 6.23 (2): subtracting the same maximal coordinate from every component leaves the
gradient of the log-sum-exp potential unchanged. -/
#check (_root_.gradient_eta_eq_gradient_eta_centered : ∀ {m : ℕ} [NeZero m]
  (μ : {μ : ℝ // 0 < μ}) (u : EuclideanSpace ℝ (Fin m)),
    ∇ (η μ) u = ∇ (η μ) (centeredByCoordinateMaximum u))
