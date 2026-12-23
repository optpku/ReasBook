/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter04.Theorem_4_3_2

-- S-021-L88
-- The exact, zero-tolerance restart strategy is stated on ConjugateGradientRun.
-- The witness has the point, the extraction and the stationarity proof.
theorem ConjugateGradientRun.CrowderWolfe.stationaryAccumulationPoint
    {n : ℕ} {f : ConjugateGradientPoint n → ℝ}
    {method : ConjugateGradientRun (ConjugateGradientPoint n) f}
    (h : method.CrowderWolfe f)
    (hb : Bornology.IsBounded (lowerLevelSetOn Set.univ f method.x0))
    (hC1 : ∀ x ∈ closure (lowerLevelSetOn Set.univ f method.x0), ContDiffAt ℝ 1 f x)
    (hl : ∃ L : NNReal, LipschitzOnWith L (gradient f) (lowerLevelSetOn Set.univ f method.x0)) :
    Nonempty (ConjugateGradientRun.StationaryAccumulationPoint f method) :=
  ConjugateGradientRun.StationaryAccumulationPoint.exists_iff.mpr
    (crowderWolfeConjugateGradient_exists_stationaryAccumulationPoint f method h hb hC1 hl)
