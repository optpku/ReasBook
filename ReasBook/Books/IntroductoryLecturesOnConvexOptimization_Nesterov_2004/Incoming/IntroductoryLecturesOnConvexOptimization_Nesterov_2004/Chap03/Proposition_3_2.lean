/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_1_1_3
import ReasLib.Analysis.Convex.FiniteEpigraph

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Proposition_3_2.lean
Proposition 3.2 generalizes from the textbook `ℝⁿ` setting to any topological space `X`.
If the finite real part of `f : X → ℝ ∪ {±∞}` is continuous on its closed finite-value
domain `dom f`, then its effective epigraph is closed in `X × ℝ`.

By `mem_finite_domain_iff`, the shared `finite_domain f` consists of the same points as
the chapter's `dom f`, namely those where `f` avoids both infinities.
Continuity on this domain implies lower semicontinuity there. The equality
`effectiveEpigraph_eq_epigraph_extendedRealRealPart` identifies the effective epigraph with
the real epigraph of the finite real part restricted to that domain, so the forward implication
of `lowerSemicontinuousOn_iff_isClosed_epigraph` gives closedness at real heights.
-/
#check (_root_.isClosed_effectiveEpigraph_of_continuousOn :
  ∀ {X : Type u} [TopologicalSpace X] {f : X → EReal},
    ContinuousOn (extendedRealRealPart f) (finite_domain f) →
    IsClosed (finite_domain f) → IsClosed (effectiveEpigraph f))

/- Lower semicontinuity of the finite real part on the same closed domain also suffices. -/
#check (_root_.isClosed_effectiveEpigraph_of_lowerSemicontinuousOn :
  ∀ {X : Type u} [TopologicalSpace X] {f : X → EReal},
    LowerSemicontinuousOn (extendedRealRealPart f) (finite_domain f) →
    IsClosed (finite_domain f) → IsClosed (effectiveEpigraph f))
