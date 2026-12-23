/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Analysis.InnerProductSpace.SphericalCap

open MeasureTheory
open scoped MeasureTheory RealInnerProductSpace

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Proposition_3_49.lean
Proposition 3.49 gives the spherical-cap estimate used in the Kelley complete-data example
(Section 3.3.2). If successive Kelley cuts keep intersecting the unit sphere, the cap ratio
`v(α) / v(0)` bounds the shrinkage of the remaining surface measure. Specializing the
intrinsic estimate to `EuclideanSpace ℝ (Fin n)` recovers the textbook formulation.
The estimate holds for the full threshold interval `[0, 1]`, including in dimension one.
The cap is cut out by `α ≤ ⟪d, x⟫` on the unit sphere, and its normalized Euclidean
Hausdorff measure is a scalar multiple of the raw Hausdorff measure in dimension
`Module.finrank ℝ E - 1`.
-/
#check (_root_.InnerProductSpace.euclideanHausdorffMeasure_sphericalCap_le :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {d : E}, ‖d‖ = 1 → ∀ {α : ℝ}, 0 ≤ α → α ≤ 1 →
      μHE[Module.finrank ℝ E - 1] (InnerProductSpace.sphericalCap d α) ≤
        μHE[Module.finrank ℝ E - 1] (InnerProductSpace.sphericalCap d 0) *
          ENNReal.ofReal (Real.rpow (1 - α ^ 2) (((Module.finrank ℝ E - 1 : ℕ) : ℝ) / 2)))
