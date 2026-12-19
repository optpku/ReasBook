/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_1_1_2
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_22
import ReasLib.Analysis.Convex.NormalCone.Sublevel

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Definition_3_1_5_3.lean
Definition 3.1.5.3 identifies membership of `-g` in the inward normal cone at `x₀` to
`{x ∈ dom f | f x ≤ f x₀}` with the textbook inequality `⟪g, x₀ - x⟫ ≥ 0` for every
`x ∈ dom f` with `f x ≤ f x₀`. Here `finite_domain f` is the textbook domain `dom f`.
Only the points in the sublevel set are required to have finite values. The equivalence
specializes the sign-reversal law for the inward normal cone to this set and unpacks its
membership condition. -/
#check (_root_.neg_mem_inwardNormalCone_sublevel_iff :
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {f : V → EReal} {x0 g : V},
    (-g) ∈ inwardNormalCone {x | x ∈ finite_domain f ∧ f x ≤ f x0} x0 ↔
      ∀ ⦃x : V⦄, x ∈ finite_domain f → f x ≤ f x0 → 0 ≤ inner ℝ g (x0 - x))
