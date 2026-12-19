/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_3
import ReasLib.Analysis.Convex.WithTopDirectionalDerivative
import Lean.Elab.Command

universe u

open Filter Set
open scoped Topology WithTopConvexAnalysis

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Theorem_3_1_12.lean
A convex `ℝ ∪ {+∞}`-valued function has a finite right directional derivative in every
direction at every interior point of its effective domain. The forward ray is eventually
in the effective domain, and the finite real secant slopes converge.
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

-- Keep the identifier used by callers that import this source module.
run_cmd Lean.modifyEnv fun env =>
  let oldName :=
    `exists_tendsto_right_directionalSlope_of_convexOn_of_mem_interior_effectiveDomain
  Lean.addAlias env oldName ``WithTopConvexAnalysis.exists_tendsto_rightDirectionalSlope
