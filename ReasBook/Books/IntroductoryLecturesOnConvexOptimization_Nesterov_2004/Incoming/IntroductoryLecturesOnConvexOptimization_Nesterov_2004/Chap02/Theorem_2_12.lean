/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Definition_1_4_16
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap02.Definition_2_14
import ReasLib.Analysis.Convex.StrongConvex.Hessian

open scoped Gradient

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap02/Theorem_2_12.lean
The textbook criterion on ℝⁿ specializes this result on a real Hilbert space with an arbitrary
seminorm. The lower-tangent inequality starts at an interior point and reaches every feasible
point, including the boundary.

The tangent-to-Hessian implication restricts the lower tangent inequality to short lines
through an interior base point. The second-order bound follows either by taking the limit
of the quadratic difference quotient or by differentiating the monotone supporting slopes
of the quadratically corrected restriction. In the reverse direction, the Hessian bound
makes the corrected restriction convex along the segment to a feasible point. Convexity of
`Q` keeps the segment in the interior before the endpoint, and continuity on `Q` extends
the estimate to that endpoint. If the interior is empty, both conditions are vacuous. -/
#check (_root_.interior_lower_tangent_iff_hessian_lower_bound :
  ∀ (p : Seminorm ℝ E) {Q : Set E} {f : E → ℝ} (μ : ℝ),
    Convex ℝ Q → ContinuousOn f Q → ContDiffOn ℝ 2 f (interior Q) →
    ((∀ x : E, x ∈ interior Q → ∀ y : E, y ∈ Q →
      f y ≥ f x + inner ℝ (∇ f x) (y - x) + (μ / 2) * (p (y - x)) ^ 2) ↔
      ∀ x ∈ interior Q, ∀ h : E, μ * (p h) ^ 2 ≤ inner ℝ (hessian f x h) h))

/- For a positive modulus the same Hessian bound on an open convex set characterizes
strong convexity with respect to the seminorm. -/
#check (_root_.StrongConvexOnWith.iff_hessian_quadratic_form_lower_bound :
  ∀ (p : Seminorm ℝ E) {μ : ℝ} {U : Set E} {f : E → ℝ},
    0 < μ → IsOpen U → Convex ℝ U → ContDiffOn ℝ 2 f U →
    (StrongConvexOnWith p μ U f ↔
      ∀ x ∈ U, ∀ h : E, μ * (p h) ^ 2 ≤ inner ℝ (hessian f x h) h))
