/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_59
import ReasLib.Analysis.Convex.VolumeRadius

open MeasureTheory

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Proposition_3_44.lean
Proposition 3.44 gives the dimension-root geometric and exponential bounds for the
stagewise Haar volume ratio. Specializing to `E = EuclideanSpace ℝ (Fin n)` recovers the
textbook `ℝⁿ` statement. -/
#check (_root_.volume_ratio_rpow_decay_under_interior_ball_condition :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hdim : 0 < Module.finrank ℝ E) {μ : Measure E} [μ.IsAddHaarMeasure]
    {Q : Set E} {ρ : ℝ} (hQ : Q.SatisfiesInteriorBallCondition ρ)
    {x0 : E} {R : ℝ} (hR : 0 ≤ R) (k : ℕ) {Ek : Set E}
    (hvol_decay :
      μ Ek ≤
        ENNReal.ofReal
          (Real.rpow (1 - 1 / (((Module.finrank ℝ E : ℝ) + 1) ^ (2 : ℕ)))
            (((k * Module.finrank ℝ E : ℕ) : ℝ) / 2)) *
          μ (Metric.closedBall x0 R)),
    Real.rpow (μ.real Ek / μ.real Q) (1 / (Module.finrank ℝ E : ℝ)) ≤
        Real.rpow (1 - 1 / (((Module.finrank ℝ E : ℝ) + 1) ^ (2 : ℕ))) ((k : ℝ) / 2) *
          Real.rpow
            (μ.real (Metric.closedBall x0 R) / μ.real Q)
            (1 / (Module.finrank ℝ E : ℝ)) ∧
      Real.rpow (1 - 1 / (((Module.finrank ℝ E : ℝ) + 1) ^ (2 : ℕ))) ((k : ℝ) / 2) *
          Real.rpow
            (μ.real (Metric.closedBall x0 R) / μ.real Q)
            (1 / (Module.finrank ℝ E : ℝ)) ≤
        (R / ρ) * Real.exp (-((k : ℝ) / (2 * (((Module.finrank ℝ E : ℝ) + 1) ^ (2 : ℕ))))))
