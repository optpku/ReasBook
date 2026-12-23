/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Theorem_3_45
import ReasLib.Analysis.Convex.StrongConvex.Minimizer

universe u

/-
In a finite-dimensional real normed space, a strongly convex objective with positive modulus
has bounded constrained sublevel sets at every real threshold. The `WithTop ℝ` lift presents
the set of feasible points whose objective values are at most the threshold.
-/
#check (@_root_.StrongConvexOn.isBounded_constrainedSublevelSet :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {Q : Set E} {f : E → ℝ} {μ α : ℝ},
    StrongConvexOn Q μ f → 0 < μ →
      Bornology.IsBounded (constrainedSublevelSet Q (((↑) : ℝ → WithTop ℝ) ∘ f) α))

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Corollary_3_2_2.lean
Corollary 3.2.2. Under the standing closedness and nonemptiness hypotheses of problem
`(3.2.13)`, a strongly convex objective with positive modulus that is continuous on the feasible
set admits a feasible minimizer. The textbook finite-dimensional Euclidean case follows from
the finite-dimensional properness instance. The existence statement follows by projection
from unique existence, with the uniqueness consequence deferred to `Corollary_3_2_3`.
-/
#check (@_root_.StrongConvexOn.exists_isMinOn_of_isClosed :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {Q : Set E} {f : E → ℝ} {μ : ℝ},
    StrongConvexOn Q μ f → 0 < μ → ContinuousOn f Q → Q.Nonempty → IsClosed Q →
      ∃ x : E, x ∈ Q ∧ IsMinOn f Q x)
