/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Definition_5_0_21
import ReasLib.Analysis.Convex.SelfConcordantAuxiliary

open scoped SelfConcordantAuxiliaryFunction

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap05/Proposition_5_0_22.lean
Proposition 5.0.22 (1). The zero-default extension of `ω(t) = t - log (1 + t)` is convex
on `(-1, ∞)`. The extension agrees with the subtype function on this interval, which is
the only domain used by `ConvexOn`. -/
#check (_root_.selfConcordantOmega_convexOn :
  ConvexOn ℝ (Set.Ioi (-1 : ℝ)) (Function.extend Subtype.val ω 0))

/- Proposition 5.0.22 (2). The zero-default extension of `ω_*(τ) = -τ - log (1 - τ)` is
convex on `(-∞, 1)`, where it agrees with the subtype function. -/
#check (_root_.selfConcordantOmegaStar_convexOn :
  ConvexOn ℝ (Set.Iio (1 : ℝ)) (Function.extend Subtype.val ω_* 0))
