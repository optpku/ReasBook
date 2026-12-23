/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap02.Definition_2_5

universe u

/- The shared dual-norm API applies to separated seminorms on finite-dimensional real
inner-product spaces, including Euclidean space `ℝⁿ`. -/

open scoped SeminormDualNorm

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Definition_3_20.lean
Definition 3.20: the dual norm attached to a norm on `ℝⁿ` is `Seminorm.dualNorm`.
Its value at `g` is the maximum of `⟪g, x⟫` over the closed unit ball of the primal norm. -/
#check (_root_.Seminorm.dualNorm :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : Seminorm ℝ E) [FiniteDimensional ℝ E] [p.IsNorm], E → ℝ)

/- The defining support-function formula uses the notation `‖g‖[p,*]`. -/
#check (_root_.Seminorm.dualNorm_apply :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : Seminorm ℝ E) [FiniteDimensional ℝ E] [p.IsNorm] (g : E),
    ‖g‖[p,*] = sSup ((fun x : E ↦ inner ℝ g x) '' {x | p x ≤ 1}))
