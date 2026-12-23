/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter02.Theorem_2_4_3
import SunYuanOptimizationTheoryMethods.Chapter02.Theorem_2_4_3.Degenerate
import SunYuanOptimizationTheoryMethods.Chapter02.Theorem_2_4_3.Local
import Mathlib.Tactic.Recall

-- S-003-L30
recall _root_.quadraticInterpolationOrder_mem_Icc :
    quadraticInterpolationOrder ∈ Set.Icc (1 : ℝ) 2

-- S-003-L35
recall _root_.quadraticInterpolationOrder_isRoot :
    quadraticInterpolationOrder ^ (3 : ℕ) = quadraticInterpolationOrder + 1

-- S-003-L40
recall _root_.quadraticInterpolationOrder_one_le :
    1 ≤ quadraticInterpolationOrder

-- S-003-L76
-- The majorant in (2.4.38) controls a root rate. A positive quotient limit
-- at the same exponent is false even for a valid nonterminating run.
recall _root_.InterpolationQuartic.counterexample :
    ContDiff ℝ 4 SecantQuartic.objective ∧ deriv SecantQuartic.objective 0 = 0 ∧ iteratedDeriv 2 SecantQuartic.objective 0 ≠ 0 ∧
    ¬ ∃ δ > 0, ∀ a b c : ℝ, let x := quadraticInterpolationSequence SecantQuartic.objective a b c
      |a - 0| < δ → |b - 0| < δ → |c - 0| < δ →
      IsValidQuadraticInterpolationRun SecantQuartic.objective 0 x →
      ∃ β, HasQOrderConvergenceTo x 0 quadraticInterpolationOrder β

recall _root_.quadraticInterpolation_local_convergenceNeighborhood
    (φ : ℝ → ℝ) (z : ℝ) (hf : ContDiffAt ℝ 4 φ z)
    (hz : deriv φ z = 0) (hn : iteratedDeriv 2 φ z ≠ 0) :
    ∃ δ, QuadraticInterpolationConvergenceNeighborhood φ z δ
