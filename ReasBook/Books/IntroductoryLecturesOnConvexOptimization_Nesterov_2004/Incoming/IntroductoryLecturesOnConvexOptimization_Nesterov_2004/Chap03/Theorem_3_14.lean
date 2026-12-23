/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Theorem_3_1_12
import ReasLib.Analysis.Convex.WithTopDirectionalDerivative

universe u

open Filter Set
open scoped Topology WithTopConvexAnalysis

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Theorem_3_14.lean
Theorem 3.14. Suppose the real representative `fun y ↦ (f y).untopD 0` of a
`WithTop ℝ`-valued function is convex on its effective domain `{y : E | f y < ⊤}`.
At any interior point `x` of this domain and in every direction `p`, the ray
`α ↦ x + α • p` stays in the effective domain for all sufficiently small positive
`α`, and the real secant slopes converge to a finite limit as `α` tends to zero
from the right. Since the base value and the eventual ray values are finite,
coercing the real slopes and their limit gives the textbook's `EReal`-valued
limit, in the setting of the one-sided directional derivative `HasDirectionalDerivAt`
of Definition 3.1.3.1.

The check refers directly to the finite real theorem used in `Theorem_3_1_12`,
formerly named `exists_tendsto_right_directionalSlope_of_convexOn_of_mem_interior_effectiveDomain`.
The one-variable convexity tools include slope monotonicity (`ConvexOn.slope_mono`)
and boundedness at interior points (`bddBelow_slope_lt_of_mem_interior`).
-/
#check (@_root_.WithTopConvexAnalysis.exists_tendsto_rightDirectionalSlope :
    ∀ {E : Type u} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
      [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
      {f : E → WithTop ℝ}, ConvexOn ℝ (dom f) (withTopRealPart f) →
      ∀ {x p : E}, x ∈ interior (dom f) →
      ∃ d : ℝ,
        (∀ᶠ α : ℝ in 𝓝[>] (0 : ℝ), x + α • p ∈ dom f) ∧
          Tendsto
            (fun α : ℝ ↦
              (withTopRealPart f (x + α • p) - withTopRealPart f x) / α)
            (𝓝[>] (0 : ℝ)) (𝓝 d))
