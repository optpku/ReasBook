/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Optimization.Algorithms.Subgradient.Barrier

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap07/Algorithm_7_14.lean
Algorithm 7.14 specifies a primal barrier subgradient run for maximizing a positive differentiable
function `ψ` on the feasible set `P₀` relative to a reference function `F` and a positive parameter
`v : NNRealˣ`. The feasible trajectory starts at `x₀ : P₀`. At each step its successor maximizes
the relative-scale objective over `P₀` in the sense of `IsMaxOn`. The objective averages the linear
gains from the scaled barrier gradients `∇ ψ(xᵢ) / ψ(xᵢ)` up to the current iterate and subtracts
the barrier penalty weight times the difference `F x - F x₀`.

The feasible subtype records membership for the initial point and all iterates.
`BarrierSubgradientMethod.iterateValue` gives the ambient iterate sequence formerly accessed by
coercion, and `BarrierSubgradientMethod.stepObjective` evaluates the history-based objective on the
run's trajectory. The later uncertain-environment variant also uses the scaled gradient.
-/
#check (_root_.BarrierSubgradientMethod :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (P0 : Set E), (E → ℝ) → (E → ℝ) → NNRealˣ → P0 → Type u)
