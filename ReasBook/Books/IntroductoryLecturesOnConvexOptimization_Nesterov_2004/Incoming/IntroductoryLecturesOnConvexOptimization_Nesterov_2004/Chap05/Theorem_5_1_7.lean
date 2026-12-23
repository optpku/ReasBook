/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Definition_5_0_13
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Definition_5_1_1
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Lemma_5_1_3
import ReasLib.Analysis.Convex.SelfConcordance.Loewner

open scoped Gradient HessianLocalNorm DikinEllipsoidNotation

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap05/Theorem_5_1_7.lean
Theorem 5.1.7: if `f` is `C³` on an open set containing the segment from `x` to `y`, its
third directional derivative satisfies the Chapter 5 local-norm bound with constant `M_f` along
that segment, the Hessian is positive along the segment, and `y ∈ W⁰[f; x](1 / M_f)`, then with
`r = ‖y - x‖[f; x]` the Hessians at `x` and `y` satisfy the Loewner-order bounds
`(1 - M_f r)^2 • ∇²f(x) ≤ ∇²f(y) ≤ (1 - M_f r)⁻² • ∇²f(x)`. -/
#check (_root_.hessian_loewner_bounds_along_segment :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {dom : Set E} {Mf : NNReal} {f : E → ℝ} {x y : E}
    (hdom_open : IsOpen dom)
    (hcont : ContDiffOn ℝ 3 f dom)
    (hsegment : segment ℝ x y ⊆ dom)
    (hpsd : ∀ ⦃z : E⦄, z ∈ segment ℝ x y → (hessian f z).IsPositive)
    (hthird : ∀ ⦃z : E⦄ (_hz : z ∈ segment ℝ x y) (u : E),
      |thirdDirectionalDerivative f z u| ≤
        2 * (Mf : ℝ) * ‖u‖[f; z] ^ (3 : ℕ))
    (hy : y ∈ W⁰[f; x](1 / (Mf : ℝ))),
    let r := ‖y - x‖[f; x]
    ((1 - (Mf : ℝ) * r) ^ (2 : ℕ)) • hessian f x ≤ hessian f y ∧
      hessian f y ≤ ((1 - (Mf : ℝ) * r) ^ (2 : ℕ))⁻¹ • hessian f x)
