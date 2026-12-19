/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Topology.Order.WithTop
import ReasLib.Optimization.LineSearch.Goldstein

-- Semantic recall: `lean_leansearch` did not surface a dedicated mathlib owner for the
-- Goldstein-rule control flow, so this file records the algorithm through explicit
-- state data, one-step dynamics, and a finite-run owner. The bracket upper endpoint
-- itself is the standard `WithTop ℝ` owner for a finite real cutoff or `+∞`.

#check @_root_.GoldsteinLineSearchState

#check @_root_.GoldsteinParameters

#check @_root_.goldsteinParameters_iff

#check @_root_.goldsteinSufficientDecrease

#check @_root_.goldsteinLowerInequality

#check @_root_.goldsteinCondition

#check @_root_.goldsteinInitialWithinUpperBound

/-- Step 1 of Goldstein line search initializes `a₀ = 0`, `b₀`, `α₀`, and `k = 0`. -/
def goldsteinLineSearchInitialState
    (α0 : ℝ) (upper0 : WithTop ℝ) : GoldsteinLineSearchState where
  lower := 0
  upper := upper0
  trial := α0
  iteration := 0

#check @_root_.GoldsteinLineSearchStepResult

#check @_root_.goldsteinLineSearchStep

#check @_root_.goldsteinLineSearchStep_eq_stop_iff

#check @_root_.GoldsteinLineSearch

#check @_root_.GoldsteinLineSearch.parameters_iff

#check @_root_.GoldsteinLineSearch.initialState

#check @_root_.GoldsteinLineSearch.step

/-- A Goldstein line-search input datum can be used as its Steps 2-4 transition map. -/
noncomputable instance {φ : ℝ → ℝ} :
    CoeFun (GoldsteinLineSearch φ)
      (fun _ ↦ GoldsteinLineSearchState → GoldsteinLineSearchStepResult) where
  coe search := search.step

/-- Evaluating a Goldstein line-search input datum as a function returns its transition map. -/
theorem GoldsteinLineSearch.coe_apply {φ : ℝ → ℝ} (search : GoldsteinLineSearch φ)
    (state : GoldsteinLineSearchState) :
    search state = search.step state := by
  -- The coercion to functions is defined to be the step map.
  rfl

#check @_root_.GoldsteinLineSearchRun

/-- A Goldstein line-search run coerces to its recorded state sequence `k ↦ (a_k, b_k, α_k, k)`. -/
instance {φ : ℝ → ℝ} : CoeFun (GoldsteinLineSearchRun φ)
    (fun _ ↦ ℕ → GoldsteinLineSearchState) where
  coe run := run.state

/-- Evaluating a Goldstein line-search run as a function returns its recorded state sequence. -/
theorem GoldsteinLineSearchRun.coe_apply {φ : ℝ → ℝ} (run : GoldsteinLineSearchRun φ)
    (k : ℕ) : run k = run.state k := by
  -- The coercion to functions is defined to be the stored state sequence.
  rfl

#check @_root_.GoldsteinLineSearchRun.parameters_iff

#check @_root_.GoldsteinLineSearchRun.terminal_goldsteinCondition
