/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap02.Definition_2_5
import ReasLib.Analysis.Seminorm.DualNorm

universe u

/- The shared API uses a real inner-product space and a seminorm `p` with the separation
hypothesis `[p.IsNorm]`. Its pointwise formula uses `Seminorm.closedBall_zero_eq`.
Chapter 2 links to the finite-dimensional specialization `Seminorm.dualNorm` and its formula
`Seminorm.dualNorm_apply`. The ambient norm is represented by `normSeminorm`.
-/

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap07/Definition_7_84.lean
Definition 7.84 defines the dual norm of a norm on `ℝⁿ` as the support function of its
closed unit ball. The shared expression uses the real supremum for a separated seminorm
`p` on any real inner-product space. -/
#check (_root_.Seminorm.dualNormSup :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : Seminorm ℝ E) [p.IsNorm], E → ℝ)

/- The companion theorem gives the defining support-function formula. -/
#check (_root_.Seminorm.dualNormSup_apply :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : Seminorm ℝ E) [p.IsNorm], ∀ g : E,
    p.dualNormSup g = sSup ((fun x : E ↦ inner ℝ g x) '' {x | p x ≤ 1}))
