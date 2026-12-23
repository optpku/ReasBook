/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Definition_1_4_6
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap02.Definition_2_39
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap02.Theorem_2_29
import ReasLib.Analysis.Convex.MaxAffineModel

universe u v

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap02/Theorem_2_39.lean
Theorem 2.39 gives the optimality criterion for a finite max-type objective.
The textbook formulation specializes to `E = EuclideanSpace ℝ (Fin n)` and
`ι = Fin m` for positive `m`.

If the affine max model drops below the objective value at a minimizer in some feasible
direction, the first-order remainder estimates show that all components decrease below
that value along a sufficiently short feasible segment, contradicting minimality.
Conversely, convexity makes each component's affine model a lower bound on the feasible
set. Thus a lower bound on the affine max model also bounds the true objective from
below on the feasible set. -/
#check (_root_.ReasLib.Analysis.Convex.isMinOn_maxTypeObjective_iff_affineModel_ge :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {ι : Type v} [Fintype ι] [Nonempty ι]
    (Q : Set E) (fs : ι → E → ℝ) (xStar : E),
    (∀ i : ι, ConvexOn ℝ Q (fs i)) →
    xStar ∈ Q →
    (∀ i : ι, DifferentiableAt ℝ (fs i) xStar) →
    (IsMinOn (maxTypeObjective fs) Q xStar ↔
      ∀ x ∈ Q, maxTypeAffineApproximation fs xStar x ≥ maxTypeObjective fs xStar))
