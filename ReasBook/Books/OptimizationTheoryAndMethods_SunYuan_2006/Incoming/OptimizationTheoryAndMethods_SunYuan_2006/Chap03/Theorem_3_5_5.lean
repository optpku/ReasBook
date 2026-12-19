/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import Mathlib.Order.Filter.Extr
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Sequences
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import SunYuanOptimizationTheoryMethods.Chapter02.Definition_2_1_extra_1
import SunYuanOptimizationTheoryMethods.Chapter02.Definition_2_2_extra_1
import ReasLib.Optimization.LineSearch.GradientAngle
import SunYuanOptimizationTheoryMethods.Chapter02.Definition_2_5_extra_3
import SunYuanOptimizationTheoryMethods.Chapter01.Definition_1_4_7
import SunYuanOptimizationTheoryMethods.Chapter03.Algorithm_3_5_4
import ReasLib.Optimization.LineSearch.ExactConvergence
import SunYuanOptimizationTheoryMethods.Chapter03.Theorem_3_5_6

import ReasLib.Optimization.Algorithms.NegativeCurvatureDirection.Convergence

open Filter

/- The two stationarity conclusions use the critical-point predicate, which is equivalent to
having zero Fréchet derivative by `ReasLib.isCriticalPoint_iff_hasFDerivAt_zero`. -/

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap03/Theorem_3_5_5.lean
Theorem 3.5.5 (1). A finite zero-tolerance run with a small-gradient stop ends at a stationary point. -/
#check (_root_.NegativeCurvatureDirectionMethodRun.lastIterate_isCriticalPoint :
  ∀ {n : ℕ} {f : NegativeCurvaturePoint n → ℝ} {D : Set (NegativeCurvaturePoint n)}
    (A : NegativeCurvatureDirectionMethodRun n f),
    A.ε = 0 → IsOpen D → ContDiffOn ℝ 2 f D → A.IsSmallGradientRun →
    (∀ k : ℕ, k ≤ A.terminalIndex + 1 → A.x k ∈ D) →
    ReasLib.IsCriticalPoint ℝ f A.lastIterate)

/- Theorem 3.5.5 (2). An infinite zero-tolerance run in a bounded closed relative sublevel
has an accumulation point there. -/
#check (_root_.ZeroToleranceNegativeCurvatureRun.exists_subseq_limit_mem_levelSet :
  ∀ {n : ℕ} {f : NegativeCurvaturePoint n → ℝ} {D : Set (NegativeCurvaturePoint n)}
    {xBar x₀ : NegativeCurvaturePoint n} {x : ℕ → NegativeCurvaturePoint n},
    Bornology.IsBounded (negativeCurvatureLevelSet D f xBar) →
    IsClosed (negativeCurvatureLevelSet D f xBar) →
    ZeroToleranceNegativeCurvatureRun f D x₀ x →
    x₀ ∈ negativeCurvatureLevelSet D f xBar →
    ∃ xStar : NegativeCurvaturePoint n,
      xStar ∈ negativeCurvatureLevelSet D f xBar ∧
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (x ∘ φ) atTop (nhds xStar))

/- Theorem 3.5.5 (3). Under open-domain C² regularity and closedness of the relative sublevel,
every accumulation point of an infinite zero-tolerance run starting there is stationary. -/
#check (_root_.ZeroToleranceNegativeCurvatureRun.subseq_limit_isCriticalPoint :
  ∀ {n : ℕ} {f : NegativeCurvaturePoint n → ℝ} {D : Set (NegativeCurvaturePoint n)}
    {xBar x₀ : NegativeCurvaturePoint n} {x : ℕ → NegativeCurvaturePoint n},
    IsOpen D → ContDiffOn ℝ 2 f D →
    IsClosed (negativeCurvatureLevelSet D f xBar) →
    ZeroToleranceNegativeCurvatureRun f D x₀ x →
    x₀ ∈ negativeCurvatureLevelSet D f xBar →
    ∀ {xStar : NegativeCurvaturePoint n} {φ : ℕ → ℕ},
      StrictMono φ → Tendsto (x ∘ φ) atTop (nhds xStar) →
      ReasLib.IsCriticalPoint ℝ f xStar)
