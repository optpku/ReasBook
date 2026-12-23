/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import ReasLib.Analysis.Convex.ClosedWithTopFunction
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Theorem_3_1_1_4

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Theorem_3_5.lean
Theorem 3.5. Every weak sublevel set at a real threshold of a closed convex
`WithTop ℝ`-valued function is closed and convex. The typed check uses
`ClosedConvexFunction f`, which applies `ClosedConvexOn` to the effective domain
of `f` and expresses closedness and convexity through the constrained epigraph. -/
#check (_root_.ClosedConvexFunction.isClosed_convex_sublevelSet :
  ∀ {X : Type u} [TopologicalSpace X] [AddCommMonoid X] [Module ℝ X]
    {f : X → WithTop ℝ} (hf : ClosedConvexFunction f) (β : ℝ),
    IsClosed {x | f x ≤ (β : WithTop ℝ)} ∧ Convex ℝ {x | f x ≤ (β : WithTop ℝ)})
