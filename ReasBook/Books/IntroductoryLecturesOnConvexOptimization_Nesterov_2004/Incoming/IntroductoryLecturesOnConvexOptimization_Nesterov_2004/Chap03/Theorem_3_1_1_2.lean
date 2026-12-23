/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_1_1_3

universe u

noncomputable section

open scoped ConvexAnalysis

variable {X : Type u} [AddCommMonoid X] [Module ℝ X]
variable (f : X → EReal)

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Theorem_3_1_1_2.lean
Theorem 3.1.1.2. The finite real part of an extended-real-valued function is convex
on its effective domain if and only if its effective epigraph in `X × ℝ` is convex.
The domain `dom f` from Definition 3.1.1.2 excludes points where `f` takes either
infinite value. By Definition 3.1.1.3, `effectiveEpigraph f` is the real epigraph
of `extendedRealRealPart f` over `dom f`, so the result is an instance of the
general epigraph criterion. The textbook's `ℝⁿ` case specializes the real-module
statement, which requires no coordinates, topology, or finite-dimensionality.
-/
#check (_root_.convexOn_iff_convex_epigraph (s := dom f) (f := extendedRealRealPart f) :
  ConvexOn ℝ (dom f) (extendedRealRealPart f) ↔ Convex ℝ (effectiveEpigraph f))

end
