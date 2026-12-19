/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter02.Theorem_2_4_1
import SunYuanOptimizationTheoryMethods.Chapter02.Theorem_2_4_1.Rate
import SunYuanOptimizationTheoryMethods.Chapter02.Theorem_2_4_1.Degenerate
import Mathlib.Tactic.Recall

noncomputable section

-- The cubic coefficient can vanish. The quartic example rules out a positive quotient
-- limit, even though the original assumptions do give the golden-ratio root rate.
#check @SecantQuartic.counterexample
#check @interpolationSecant_hasRRate_goldenRatio

-- S-002-L83
recall _root_.interpolationSecant_local_hasQOrder_goldenRatio (φ : ℝ → ℝ) (αStar : ℝ)
    (h_smooth : ContDiffAt ℝ 3 φ αStar)
    (h_stationary : deriv φ αStar = 0)
    (h_nondegenerate : iteratedDeriv 2 φ αStar ≠ 0)
    (hc : iteratedDeriv 3 φ αStar ≠ 0) :
    ∃ δ > 0, ∀ a₀ a₁ : ℝ,
      let α := interpolationSecantSequence φ a₀ a₁
      |a₀ - αStar| < δ →
      |a₁ - αStar| < δ →
      (∀ k : ℕ, interpolationSecantStepDenominator φ (α k) (α (k + 1)) ≠ 0) →
      ∃ β : ℝ, HasQOrderConvergenceTo α αStar Real.goldenRatio β

end
