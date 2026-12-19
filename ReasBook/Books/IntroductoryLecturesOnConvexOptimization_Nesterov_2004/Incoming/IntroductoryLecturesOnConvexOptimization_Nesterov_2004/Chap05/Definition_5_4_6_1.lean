/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Analysis.Convex.ConeConcavity

universe u v

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap05/Definition_5_4_6_1.lean
Definition 5.4.6.1 describes cone concavity for a vector-valued ambient map `ξ : E₁ → E₂`.
The domain `Q₁` is closed and convex, and the bundled convex cone `K` is closed.
The map is `C³` on `interior Q₁`, and the negated second within-domain directional derivative
belongs to `K` at each interior point and in every direction. The class projections expose
these conditions, with cone closedness inherited through `Fact`. The later beta compatibility
condition uses the same second-derivative data. -/
#check (@_root_.IsThreeTimesContDiffConcaveOnWith :
  ∀ {E₁ : Type u} {E₂ : Type v}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂],
    Set E₁ → ConvexCone ℝ E₂ → (E₁ → E₂) → Prop)
