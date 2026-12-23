/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap02.Theorem_2_10
import ReasLib.Analysis.Convex.StrongConvex

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Definition_3_2_2.lean
Definition 3.2.2: a real-valued function is strongly convex on the feasible set `Q` exactly
when there exists a positive modulus `μ` such that `StrongConvexOn Q μ f`. Equivalently,
`Q` is convex and the textbook quadratic segment upper bound holds for some positive modulus.
The same witness passes through the equivalence by `strongConvexOn_iff_quadratic_jensen_bound`
for each fixed modulus. -/
#check (_root_.exists_pos_strongConvexOn_iff_quadratic_jensen_bound :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Q : Set E} {f : E → ℝ},
    (∃ μ > 0, StrongConvexOn Q μ f) ↔
      Convex ℝ Q ∧
        ∃ μ > 0,
          ∀ x ∈ Q, ∀ y ∈ Q, ∀ α ∈ Set.Icc (0 : ℝ) 1,
            f (α • x + (1 - α) • y) ≤
              α * f x + (1 - α) * f y -
                (μ / 2) * α * (1 - α) * ‖x - y‖ ^ (2 : ℕ))
