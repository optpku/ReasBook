/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_3
import ReasLib.Analysis.Convex.WithTopFunction

universe u

open scoped WithTopConvexAnalysis

variable {X : Type u} [AddCommMonoid X] [Module ℝ X]
variable (f : X → WithTop ℝ)

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Theorem_3_3.lean
Theorem 3.3. Convexity of an `ℝ ∪ {+∞}`-valued function on its effective domain is equivalent to
convexity of its effective epigraph in the ambient product space.

`ReasLib.Analysis.Convex.WithTopFunction` defines the effective domain `dom f = {x | f x < ⊤}`,
the finite real part `withTopRealPart f` with zero fallback, and the effective epigraph
`WithTopConvexAnalysis.effectiveEpigraph f = constrainedEpigraph (dom f) f`.
The library proof applies mathlib's `convexOn_iff_convex_epigraph` to `withTopRealPart f` on
`dom f`, then identifies the ordinary epigraph there with the effective epigraph by
`WithTopConvexAnalysis.effectiveEpigraph_eq_epigraph_withTopRealPart`.
-/
#check (_root_.WithTopConvexAnalysis.convexOn_iff_convex_effective_epigraph f :
  ConvexOn ℝ (dom f) (withTopRealPart f) ↔
    Convex ℝ (WithTopConvexAnalysis.effectiveEpigraph f))
