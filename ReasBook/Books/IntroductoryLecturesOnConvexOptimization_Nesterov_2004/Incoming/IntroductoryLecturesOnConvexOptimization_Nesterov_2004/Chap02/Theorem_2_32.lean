/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap02.Definition_2_14
import ReasLib.Analysis.Convex.StrongConvex.Minimizer

universe u

/-
The arbitrary-norm hypothesis is expressed by `StrongConvexOnWith p μ Q f`, where `p` is a
separated seminorm, `μ` is the modulus, `Q` is the feasible set, and `f` is the objective.
On a finite-dimensional real normed space, `StrongConvexOnWith.exists_pos_strongConvexOn`
passes to ambient-norm strong convexity with a positive modulus. The related ambient-norm
formulation is `StrongConvexOn.existsUnique_isMinOn_of_isClosed`.

This source entry checks the unique-minimizer theorem in the shared strongly convex
minimization module.
-/

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap02/Theorem_2_32.lean
Theorem 2.32. A continuous objective that is strongly convex with respect to a separated
seminorm has a unique minimizer on a nonempty closed feasible set in a finite-dimensional
real normed space. -/
#check (@_root_.StrongConvexOnWith.existsUnique_isMinOn_of_isClosed :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {p : Seminorm ℝ E} [Seminorm.IsNorm p] {μ : ℝ} {Q : Set E} {f : E → ℝ},
    StrongConvexOnWith p μ Q f → ContinuousOn f Q → Q.Nonempty → IsClosed Q →
    ∃! xStar : E, xStar ∈ Q ∧ IsMinOn f Q xStar)
