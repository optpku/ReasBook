/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Algorithm_1_6_1
import ReasLib.Analysis.Calculus.Gradient.Hessian.Matrix
import ReasLib.Optimization.Algorithms.GradientDescent.QuarticSaddle

open Filter
open scoped Gradient

/- For the planar quartic, coordinatewise differentiation gives the gradient
`(x₁, x₂^3 - x₂)` and the Hessian `diag(1, 3 x₂² - 1)`. Stationarity is equivalent to
`x₁ = 0` and `x₂ (x₂² - 1) = 0`. At either side point `(0, s)` with `s² = 1`, the
Hessian is positive definite. The objective difference from either side point also
has the sum-of-squares expression `y₁² / 2 + (y₂² - 1)² / 4`, which vanishes exactly
at the two side points. -/
#check (_root_.QuarticSaddle.gradient_objective_eq :
    ∀ x : EuclideanSpace ℝ (Fin 2), ∇ QuarticSaddle.objective x =
      EuclideanSpace.single 0 (x 0) + EuclideanSpace.single 1 (x 1 ^ 3 - x 1))

#check (_root_.QuarticSaddle.hessian_objective_eq :
    ∀ x : EuclideanSpace ℝ (Fin 2), ConvexAnalysis.hessian QuarticSaddle.objective x =
      !![1, 0; 0, 3 * x 1 ^ 2 - 1])

#check (_root_.QuarticSaddle.stationary_iff :
    ∀ x : EuclideanSpace ℝ (Fin 2), HasGradientAt QuarticSaddle.objective 0 x ↔
      x = 0 ∨ x = EuclideanSpace.single (1 : Fin 2) (-1 : ℝ) ∨
        x = EuclideanSpace.single (1 : Fin 2) (1 : ℝ))

#check (_root_.QuarticSaddle.neg_side_strict_local_min :
    let a := EuclideanSpace.single (1 : Fin 2) (-1 : ℝ)
    ∃ ε > 0, ∀ ⦃y : EuclideanSpace ℝ (Fin 2)⦄, y ≠ a → dist y a < ε →
      QuarticSaddle.objective a < QuarticSaddle.objective y)

#check (_root_.QuarticSaddle.pos_side_strict_local_min :
    let a := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
    ∃ ε > 0, ∀ ⦃y : EuclideanSpace ℝ (Fin 2)⦄, y ≠ a → dist y a < ε →
      QuarticSaddle.objective a < QuarticSaddle.objective y)

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap01/Proposition_1_6_12.lean
Proposition 1.6.12 (1): every quartic-example gradient trajectory started at `(1, 0)` stays
on the horizontal axis `x₂ = 0`. The second gradient component vanishes on that axis,
so every gradient step preserves the second coordinate, for any real step size. -/
#check (_root_.QuarticSaddle.gradient_method_axis_invariant :
    ∀ (stepSize : ℕ → ℝ) (k : ℕ),
      (gradientMethod stepSize QuarticSaddle.objective
        (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) k) 1 = 0)

/- Proposition 1.6.12 has two source-facing layers in this formalization:
the universal horizontal-axis invariance of trajectories started at `(1, 0)`, and the corrected
unit-step convergence-to-a-nonminimizing-stationary-point conclusion from
`Example_1_6_11`. The latter is reused through the owner theorem
`QuarticSaddle.unit_step_tendsto_nonminimizing_stationary_point`, which is checked below. -/
/- Proposition 1.6.12 (2): for the constant unit-step schedule, the quartic-example trajectory
started at `(1, 0)` converges to `(0, 0)`, and this limit point is stationary but not a local
minimum for `QuarticSaddle.objective`. -/
#check (_root_.QuarticSaddle.unit_step_tendsto_nonminimizing_stationary_point :
    Tendsto
      (gradientMethod (fun _ : ℕ ↦ (1 : ℝ))
        QuarticSaddle.objective (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)))
      atTop (nhds (0 : EuclideanSpace ℝ (Fin 2))) ∧
      HasGradientAt QuarticSaddle.objective 0 (0 : EuclideanSpace ℝ (Fin 2)) ∧
      ¬ IsLocalMin QuarticSaddle.objective (0 : EuclideanSpace ℝ (Fin 2)))
