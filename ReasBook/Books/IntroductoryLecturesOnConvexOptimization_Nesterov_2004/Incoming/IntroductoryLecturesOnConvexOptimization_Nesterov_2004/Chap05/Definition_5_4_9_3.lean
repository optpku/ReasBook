/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Theorem_5_3_5
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Definition_5_4_8_12
import ReasLib.Analysis.Convex.PowerEpigraphBarrier

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap05/Definition_5_4_9_3.lean
Definition 5.4.9.3 uses the textbook scalar sub-function
`f(y, t) = -log t - log (t^(2 / p) - y^2)` for a real exponent `p`.
`ReasLib.Analysis.Convex.PowerEpigraphBarrier` defines this total real-valued function,
gives its coordinate formula, and characterizes the points where both logarithmic arguments
are positive. These are exactly the points with `t > 0` for which `(y, t^(2 / p))` lies in the
strict epigraph of the square function on `Set.univ`, using the strict epigraph API from
`ReasLib.Analysis.Convex.SelfConcordance.EpigraphBarrier`. -/
#check (_root_.separableLogBarrierF4 : ℝ → ℝ × ℝ → ℝ)

#check (_root_.separableLogBarrierF4_apply : ∀ (p y t : ℝ),
    _root_.separableLogBarrierF4 p (y, t) =
      -Real.log t - Real.log (Real.rpow t (2 / p) - y ^ (2 : ℕ)))

#check (_root_.ConvexAnalysis.strictConstrainedEpigraph :
    {E : Type _} → Set E → (E → ℝ) → Set (E × ℝ))

#check (_root_.ConvexAnalysis.mem_strictConstrainedEpigraph_iff :
    ∀ {E : Type _} {dom : Set E} {f : E → ℝ} {p : E × ℝ},
      p ∈ _root_.ConvexAnalysis.strictConstrainedEpigraph dom f ↔ p.1 ∈ dom ∧ f p.1 < p.2)

#check (_root_.powerEpigraphBarrier_domain_iff : ∀ (p y t : ℝ),
    0 < t ∧ 0 < Real.rpow t (2 / p) - y ^ 2 ↔
      0 < t ∧
        (y, Real.rpow t (2 / p)) ∈
          _root_.ConvexAnalysis.strictConstrainedEpigraph Set.univ (fun x : ℝ ↦ x ^ (2 : ℕ)))
