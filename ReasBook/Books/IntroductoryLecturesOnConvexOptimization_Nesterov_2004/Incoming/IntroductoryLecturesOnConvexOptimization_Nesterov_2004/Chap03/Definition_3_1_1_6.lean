/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat

universe u v

/-
IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Definition_3_1_1_6.lean
Definition 3.1.1.6 describes the closed ball of a seminorm `p : Seminorm ℝ E`
with center `x₀ : E` and radius `r : ℝ`. It consists of the points `x`
such that `p (x - x₀) ≤ r`. The checks give the construction and its defining
membership equivalence for a seminorm over a general seminormed ring.
The zero-center specializations are `Seminorm.mem_closedBall_zero` and
`Seminorm.closedBall_zero_eq`.
-/
#check (_root_.Seminorm.closedBall :
  ∀ {𝕜 : Type u} {E : Type v} [SeminormedRing 𝕜] [AddCommGroup E] [SMul 𝕜 E],
    Seminorm 𝕜 E → E → ℝ → Set E)

#check (_root_.Seminorm.mem_closedBall :
  ∀ {𝕜 : Type u} {E : Type v} [SeminormedRing 𝕜] [AddCommGroup E] [SMul 𝕜 E]
    (p : Seminorm 𝕜 E) {x y : E} {r : ℝ},
      y ∈ p.closedBall x r ↔ p (y - x) ≤ r)
