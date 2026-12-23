/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_3
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Theorem_3_2
import ReasLib.Analysis.Convex.WithTopFunction

universe u

open scoped WithTopConvexAnalysis

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Theorem_3_1_1.lean
Theorem 3.1.1 on `ℝⁿ`, stated here on an arbitrary real module. The effective domain `dom f`
consists of the points where `f` is finite, and `withTopRealPart f` reads off those finite values.
Convexity of this real representative on `dom f` is equivalent to convexity of the domain and
the secant-line lower bound at every forward extrapolation point that stays in the domain.
The shared WithTop criterion specializes the scalar affine-ray criterion to this domain. -/
#check (@_root_.WithTopConvexAnalysis.convexOn_iff_affine_ray_inequality :
    ∀ {X : Type u} [AddCommGroup X] [Module ℝ X] (f : X → WithTop ℝ),
    ConvexOn ℝ (dom f) (withTopRealPart f) ↔
      Convex ℝ (dom f) ∧
      ∀ ⦃x y : X⦄, x ∈ dom f → y ∈ dom f →
        ∀ ⦃β : ℝ⦄, 0 ≤ β →
          y + β • (y - x) ∈ dom f →
            withTopRealPart f (y + β • (y - x)) ≥
              withTopRealPart f y + β * (withTopRealPart f y - withTopRealPart f x))
