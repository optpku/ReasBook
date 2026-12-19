/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_1_1_3
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Definition_5_0_27
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Definition_5_3_2
import ReasLib.Analysis.Convex.SelfConcordance.Conjugate

open scoped ConvexAnalysis Gradient

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap05/Proposition_5_3_4.lean
Proposition 5.3.4. Let `F_* = extendedRealRealPart (f⋆)`. The chapter domain `dom (f⋆)`
excludes both infinite values and agrees with `finite_domain (f⋆)`. Suppose `F_*` is standard
self-concordant on this domain, satisfies relation (5.1.34), `∇F_*(s) = ∇²F_*(s) s`,
and obeys `⟪s, ∇²F_*(s) s⟫ ≤ ν` there. Then `F_*` is a `ν`-self-concordant barrier
on the same domain.

The Hessian is positive and symmetric. Expanding its nonnegative quadratic form at
`u - s` bounds `2 ⟪∇²F_*(s) s, u⟫ - ⟪u, ∇²F_*(s) u⟫` by `⟪s, ∇²F_*(s) s⟫`.
Relation (5.1.34) turns this into the barrier parameter inequality.
-/
#check (@_root_.ConvexAnalysis.fenchelDual_realPart_isSelfConcordantBarrierOnWith :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → WithTop ℝ} {ν : NNReal},
    (∀ ⦃s : E⦄, s ∈ finite_domain (f⋆) →
      ∇ (extendedRealRealPart (f⋆)) s = hessian (extendedRealRealPart (f⋆)) s s) →
    ConvexAnalysis.IsStandardSelfConcordantOn (finite_domain (f⋆)) (extendedRealRealPart (f⋆)) →
    (∀ s ∈ finite_domain (f⋆),
      inner ℝ s (hessian (extendedRealRealPart (f⋆)) s s) ≤ (ν : ℝ)) →
    ConvexAnalysis.IsSelfConcordantBarrierOnWith (finite_domain (f⋆)) ν (extendedRealRealPart (f⋆)))
