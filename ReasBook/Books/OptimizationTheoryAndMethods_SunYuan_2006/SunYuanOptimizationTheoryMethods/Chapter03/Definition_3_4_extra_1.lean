/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Analysis.Calculus.DSlope
import ReasLib.Analysis.Calculus.DifferenceQuotient
import Mathlib.Tactic.Recall

-- Semantic recall: mathlib's canonical finite-difference owner is `dslope`, and
-- `HasDerivAt.tendsto_slope_zero` / `hasDerivAt_iff_tendsto_slope_zero` express
-- that these finite-difference quotients approximate the derivative as the step tends to `0`.

open Filter
open scoped Topology

/- Chapter03 Definition 3.4-extra-1: finite-difference Newton's method replaces the exact
derivative data in Newton's method by finite-difference quotients. In mathlib, the canonical
finite-difference quotient at `x` with step `h` is `dslope f x (x + h)`, and its convergence to
the derivative is recorded by the slope-limit API below. -/

/-- Helper for Chapter03 Definition 3.4-extra-1: for a nonzero step `h`, the canonical
finite-difference quotient `dslope f x (x + h)` is the textbook forward quotient
`(f (x + h) - f x) / h`. -/
theorem dslope_add_eq_finiteDifferenceQuotient (f : ℝ → ℝ) (x h : ℝ) (hh : h ≠ 0) :
    dslope f x (x + h) = (f (x + h) - f x) / h := by
  -- Rewrite `dslope` to the usual slope formula away from the diagonal.
  rw [dslope_of_ne _ (by simpa using hh), slope_def_field]
  -- Normalize the denominator from `(x + h) - x` to `h`.
  congr 1
  ring

#check @_root_.hasDerivAt_iff_tendsto_dslope_add
example {f : ℝ → ℝ} {f' x : ℝ} :
    HasDerivAt f f' x ↔ Tendsto (fun h ↦ dslope f x (x + h)) (𝓝 0) (𝓝 f') := by
  apply _root_.hasDerivAt_iff_tendsto_dslope_add <;> assumption

#check @_root_.HasDerivAt.tendsto_dslope_add
example {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    Tendsto (fun h ↦ dslope f x (x + h)) (𝓝 0) (𝓝 f') := by
  apply _root_.HasDerivAt.tendsto_dslope_add <;> assumption
