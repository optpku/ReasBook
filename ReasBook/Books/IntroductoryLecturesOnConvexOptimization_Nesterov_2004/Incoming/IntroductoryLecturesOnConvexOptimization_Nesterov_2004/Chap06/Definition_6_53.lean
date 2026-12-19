/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Optimization.Algorithms.WeightSequence
import ReasLib.Optimization.Algorithms.LinearOracleError

open scoped BigOperators

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap06/Definition_6_53.lean
Definition 6.53 gives the accumulated weights `A_t = ∑_{k=0}^t a_k` attached to the sequence
`a_t`. -/
#check (_root_.accumulatedWeights : (ℕ → ℝ) → ℕ → ℝ)

namespace WeightSequenceNotation

/- Source-facing Lean notation for the textbook accumulated weights `A_t`. -/
scoped notation:max "A[" a:arg "](" t:arg ")" => accumulatedWeights a t

end WeightSequenceNotation

open scoped WeightSequenceNotation

#check (_root_.accumulatedWeights_apply :
  ∀ (a : ℕ → ℝ) (t : ℕ), A[a](t) = ∑ k ∈ Finset.range (t + 1), a k)

#check (_root_.weightCoefficient : (ℕ → ℝ) → ℕ → ℝ)

namespace WeightSequenceNotation

/- Source-facing Lean notation for the textbook coefficients `τ_t`. -/
scoped notation:max "τ[" a:arg "](" t:arg ")" => weightCoefficient a t

end WeightSequenceNotation

#check (_root_.weightCoefficient_apply :
  ∀ (a : ℕ → ℝ) (t : ℕ), τ[a](t) = a (t + 1) / accumulatedWeights a (t + 1))

/- The Chapter 6 weighted oracle-error accumulation uses the initial term `V₀`, weights `a_t`,
per-step coefficient `G_ν`, diameter bound `D`, and exponent `ν`. It is reused in the
error terms `B_{ν,t}` and `C_{v,t}`. -/
#check (_root_.linearOptimizationOracleErrorBound : ℝ → (ℕ → ℝ) → ℝ → ℝ → ℝ → ℕ → ℝ)

#check (_root_.linearOptimizationOracleErrorBound_def :
  ∀ (V0 : ℝ) (a : ℕ → ℝ) (Gν D ν : ℝ) (t : ℕ),
    linearOptimizationOracleErrorBound V0 a Gν D ν t =
      a 0 * V0 +
        Finset.sum (Finset.Icc 1 t)
            (fun k ↦ Real.rpow (a k) (1 + ν) / Real.rpow (A[a](k)) ν) *
          Gν * Real.rpow D (1 + ν))
