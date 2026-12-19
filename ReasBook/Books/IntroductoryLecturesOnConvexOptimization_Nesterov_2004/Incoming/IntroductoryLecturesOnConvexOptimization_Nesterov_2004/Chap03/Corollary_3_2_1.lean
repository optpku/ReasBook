/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Theorem_3_44

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Corollary_3_2_1.lean
Corollary 3.2.1 gives a quadratic affine lower bound for a real-valued objective
`f` that is `μ`-strongly convex on a feasible set `Q` in a real inner-product
space. A relative subgradient `g ∈ ∂[Q] f(x)` at `x` gives the bound at every
`y ∈ Q`. The relative subgradient membership characterization gives feasibility
of `x` and affine lower support on `Q`.

`Theorem_3_44` exposes the generic theorem from
`ReasLib.Analysis.Convex.StrongConvex.Subdifferential`.
-/
#check (@_root_.StrongConvexOn.lower_bound_of_mem_subdifferentialWithin :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Q : Set E} {μ : ℝ} {f : E → ℝ} {x y g : E},
    StrongConvexOn Q μ f → g ∈ _root_.subdifferentialWithin Q f x → y ∈ Q →
      f y ≥ f x + inner ℝ g (y - x) + (μ / 2) * ‖y - x‖ ^ (2 : ℕ))
