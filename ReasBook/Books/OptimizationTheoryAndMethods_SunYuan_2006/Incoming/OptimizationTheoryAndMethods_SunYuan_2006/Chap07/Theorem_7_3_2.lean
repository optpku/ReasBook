/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import SunYuanOptimizationTheoryMethods.Chapter07.Definition_7_3_extra_1
import Mathlib
import ReasLib.Optimization.LeastSquares.DampedAngle

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap07/Theorem_7_3_2.lean
Chapter07 Theorem 7.3.2: fix a Jacobian matrix `J` and a vector `g`, and for each
damping parameter `μ > 0` let `s μ` solve the regularized normal equation
`(Jᵀ * J + μ • 1).mulVec (s μ) = -g`. Then the angle between `s μ` and `-g` is antitone on
`Set.Ioi 0`, so it does not increase as `μ` increases.
-/
#check (_root_.LevenbergMarquardt.angle_antitoneOn :
  ∀ {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ)
    (g : EuclideanSpace ℝ (Fin n)) (s : ℝ → EuclideanSpace ℝ (Fin n)),
    (∀ ⦃μ : ℝ⦄, 0 < μ → solvesLevenbergMarquardtNormalEquation J g μ (s μ)) →
    AntitoneOn (fun μ : ℝ ↦ InnerProductGeometry.angle (s μ) (-g)) (Set.Ioi 0))
