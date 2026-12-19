/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Lemma_3_1_7
import ReasLib.Analysis.Convex.Subdifferential.WithTopGradient

open scoped Gradient WithTopConvexAnalysis

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Lemma_3_7.lean
In the chapter's extended-valued subdifferential calculus, `dom` and `withTopRealPart`
from Definition 3.3 give the effective domain and its finite real-valued representative.
Definition 3.1.5 gives the subgradient predicate `IsSubgradientAt` and the set-valued
`subdifferential`. If the real part is convex on the effective domain and differentiable
at an interior point, the subdifferential there is the singleton containing its gradient.
The check uses the same ReasLib theorem as the entry for Lemma 3.1.7. -/
#check (@_root_.subdifferential_eq_singleton_gradient :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → WithTop ℝ} (hf : ConvexOn ℝ (dom f) (withTopRealPart f)) {x : E}
    (hx : x ∈ interior (dom f))
    (hfd : DifferentiableAt ℝ (withTopRealPart f) x),
    ∂ f(x) = {∇ (withTopRealPart f) x})
