/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_1_1_3
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Theorem_3_2
import ReasLib.Analysis.Convex.FiniteSecant

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Theorem_3_1_1_1.lean
Theorem 3.1.1.1 characterizes convexity of the real part on the chapter's effective
domain `dom f`. By `mem_finite_domain_iff` and `mem_extendedRealEffectiveDomain_iff`,
`finite_domain f` and `dom f` both consist of the points where `f` takes neither
`⊤` nor `⊥`. Specializing `X` to `EuclideanSpace ℝ (Fin n)` recovers the textbook
`ℝⁿ` statement. -/
#check (_root_.ERealFunction.convexOn_finiteDomain_iff_affine_ray_inequality :
    ∀ {X : Type u} [AddCommGroup X] [Module ℝ X] (f : X → EReal),
    ConvexOn ℝ (finite_domain f) (extendedRealRealPart f) ↔
      Convex ℝ (finite_domain f) ∧
      ∀ ⦃x y : X⦄, x ∈ finite_domain f → y ∈ finite_domain f →
        ∀ ⦃β : ℝ⦄, 0 ≤ β →
          y + β • (y - x) ∈ finite_domain f →
            extendedRealRealPart f (y + β • (y - x)) ≥
              extendedRealRealPart f y +
                β * (extendedRealRealPart f y - extendedRealRealPart f x))
