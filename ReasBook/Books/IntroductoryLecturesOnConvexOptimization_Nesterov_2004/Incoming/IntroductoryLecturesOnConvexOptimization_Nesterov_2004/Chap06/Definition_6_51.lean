/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.FenchelPrimalExtension
import ReasLib.Analysis.Convex.WithTopFunction

universe u

set_option linter.hashCommand false in
open Classical in
/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap06/Definition_6_51.lean
Definition 6.51 describes the `WithTop ℝ`-valued indicator of a closed convex set `Q ⊆ E`.
It equals `0` on `Q` and `+∞` outside `Q`, so it is the zero-function specialization of
`fenchelPrimalExtension`. The formula only uses membership and applies to any set `Q`. -/
#check (_root_.fenchelPrimalExtension_zero_apply :
  ∀ {E : Type u} (Q : Set E) (x : E),
    fenchelPrimalExtension Q (fun _ : E ↦ (0 : ℝ)) x =
      if x ∈ Q then (0 : WithTop ℝ) else ⊤)
