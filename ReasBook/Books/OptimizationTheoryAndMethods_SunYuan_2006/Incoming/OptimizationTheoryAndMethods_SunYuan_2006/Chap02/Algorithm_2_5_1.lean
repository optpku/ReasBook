/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import ReasLib.Optimization.LineSearch.Goldstein

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap02/Algorithm_2_5_1.lean
Chapter02 Algorithm 2.5.1 (Inexact Line Search with Goldstein Rule).
The accepted terminal step of a Goldstein line-search run satisfies the Goldstein rule. -/
#check (_root_.GoldsteinLineSearchRun.terminal_goldsteinCondition :
  ∀ {φ : ℝ → ℝ} (run : GoldsteinLineSearchRun φ),
    goldsteinCondition φ run.φPrime0 run.ρ (run.state run.terminalIndex).trial)
