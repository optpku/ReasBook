/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_55
import ReasLib.Optimization.BestValue.ClosedBall
import ReasLib.Optimization.Algorithms.CuttingPlane.BestValue

universe u v

open MeasureTheory

#check (_root_.IsMinOn.sInf_image_closedBall_eq :
  ∀ {X : Type u} [PseudoMetricSpace X]
    {f : X → ℝ} {xStar : X} {R : ℝ}
    (_ : 0 ≤ R)
    (_ : IsMinOn f (Metric.closedBall xStar R) xStar),
    sInf (f '' Metric.closedBall xStar R) = f xStar)

#check (_root_.IsMinOn.closedBall_gap_le :
  ∀ {X : Type u} [PseudoMetricSpace X]
    {f : X → ℝ} {xStar x : X} {R : ℝ} {M : NNReal}
    (_ : LipschitzOnWith M f (Metric.closedBall xStar R))
    (_ : IsMinOn f (Metric.closedBall xStar R) xStar)
    (_ : x ∈ Metric.closedBall xStar R),
    f x - sInf (f '' Metric.closedBall xStar R) ≤ (M : ℝ) * dist x xStar)

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Theorem_3_54.lean:
Theorem 3.54: let `μ` be the comparison measure used in the selected-point decay estimate, let
`xSeq` be the feasible subsequence produced by the cutting-plane iterates,
let `i(k)` be the corresponding feasible index, and let `f_{i(k)}^*` be the best
objective value `bestFunctionValueUpTo (fun j ↦ f (xSeq j)) (i k)` among the first `i(k) + 1`
feasible points. If `f` is `M`-Lipschitz on `B₂(xStar, R)`, if `xStar` realizes the infimum `f^*`
on that ball, and if the selected feasible iterate
`xSeq (i k)` satisfies the standard cutting-plane distance estimate
`‖xSeq (i k) - xStar‖ ≤ R (1 - 1 / (dim + 1)^2)^(k / 2)
  (vol(B₂(x0, R)) / vol(Q))^(1 / dim)`,
where `dim = Module.finrank ℝ E` and `vol = Measure.real μ`, then the same decay estimate holds
for the objective gap `f_{i(k)}^* - f^*`. Taking `μ = volume` and specializing to
`E = EuclideanSpace ℝ (Fin n)` recovers the textbook `ℝⁿ` statement.
The selected-point bound gives the Lipschitz gap relative to the attained closed-ball infimum.
The best sampled value is at most the selected value, since the prefix includes the selected index.
-/
#check (_root_.CuttingPlane.bestValue_gap_le :
  ∀ {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E]
    (μ : Measure E)
    {f : E → ℝ} {xStar x0 : E} {R : ℝ} {M : NNReal} {Q : Set E}
    {xSeq : ℕ → E} {i : ℕ → ℕ}
    (k : ℕ)
    (_ : LipschitzOnWith M f (Metric.closedBall xStar R))
    (_ : IsMinOn f (Metric.closedBall xStar R) xStar)
    (_ : xSeq (i k) ∈ Metric.closedBall xStar R)
    (_ :
      ‖xSeq (i k) - xStar‖ ≤
        R *
          Real.rpow (1 - 1 / (((Module.finrank ℝ E : ℝ) + 1) ^ (2 : ℕ))) ((k : ℝ) / 2) *
            Real.rpow
              (Measure.real μ (Metric.closedBall x0 R) / Measure.real μ Q)
              (1 / (Module.finrank ℝ E : ℝ))),
    bestFunctionValueUpTo (fun j ↦ f (xSeq j)) (i k) -
        sInf (f '' Metric.closedBall xStar R) ≤
      (M : ℝ) * R *
        Real.rpow (1 - 1 / (((Module.finrank ℝ E : ℝ) + 1) ^ (2 : ℕ))) ((k : ℝ) / 2) *
          Real.rpow
            (Measure.real μ (Metric.closedBall x0 R) / Measure.real μ Q)
            (1 / (Module.finrank ℝ E : ℝ)))
