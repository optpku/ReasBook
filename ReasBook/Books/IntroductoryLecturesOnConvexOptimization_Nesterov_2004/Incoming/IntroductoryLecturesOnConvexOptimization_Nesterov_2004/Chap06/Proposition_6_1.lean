/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_1_1_2
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap06.Definition_6_1
import ReasLib.Analysis.Convex.Conjugate.StrongDual

open scoped NNReal

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap06/Proposition_6_1.lean
The upper linear-growth bound `f x ≤ f 0 + L * ‖x‖` confines the finite-value domain of the
Fenchel conjugate on the continuous dual to the closed dual ball of radius `L` centered at zero.
The chapter's `dom` and the shared `finite_domain` agree by their membership criteria
`mem_extendedRealEffectiveDomain_iff` and `mem_finite_domain_iff`, which both exclude `⊤` and `⊥`.

If `‖s‖ > L`, there is a unit vector `u` with `s u > L`. Along the ray `t • u` the
Fenchel maximand is bounded below by `t * (s u - L) - f 0`, which tends to `+∞`.
The conjugate is therefore infinite at `s`. Closed-ball containment gives bornological
boundedness. The argument applies to arbitrary real normed spaces and real-valued functions,
including radius zero.
-/
#check (_root_.finite_domain_strongFenchelConjugate_subset_closedBall :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (L : NNReal) (hgrowth : ∀ x : E, f x ≤ f 0 + (L : ℝ) * ‖x‖),
    finite_domain (strongFenchelConjugate f) ⊆ Metric.closedBall 0 L)

#check (_root_.isBounded_finite_domain_strongFenchelConjugate :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (L : NNReal) (hgrowth : ∀ x : E, f x ≤ f 0 + (L : ℝ) * ‖x‖),
    Bornology.IsBounded (finite_domain (strongFenchelConjugate f)))
