/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_4_4.Setup
import Mathlib.Order.Filter.Basic

noncomputable section

open Filter

section Chapter05Theorem544SecantCondition

variable {n : ℕ}

/-- Denominator-safe source formulation of the Chapter 5 secant condition `(5.4.4)` for a scaled
quasi-Newton run: the secant-error ratio tends to `0`, and the iterates avoid the exact root on a
tail so the step-ratio argument used after `(5.4.13)` and `(5.4.14)` is well-defined. -/
def HasDenominatorSafeSecantCondition
    {D : Set (QuasiNewtonPoint n)}
    (F : QuasiNewtonPoint n → QuasiNewtonPoint n)
    (xStar : QuasiNewtonPoint n)
    (A : ScaledQuasiNewtonSetup F D) : Prop :=
  Tendsto (quasiNewtonSecantErrorRatio F xStar A.B A.x) atTop (nhds 0) ∧
    ∀ᶠ k in atTop, A.x k ≠ xStar

namespace HasDenominatorSafeSecantCondition

/-- The denominator-safe Chapter 5 secant condition carries the raw secant-error limit. -/
theorem secantError
    {D : Set (QuasiNewtonPoint n)}
    {F : QuasiNewtonPoint n → QuasiNewtonPoint n}
    {xStar : QuasiNewtonPoint n}
    {A : ScaledQuasiNewtonSetup F D}
    (h : HasDenominatorSafeSecantCondition F xStar A) :
    Tendsto (quasiNewtonSecantErrorRatio F xStar A.B A.x) atTop (nhds 0) :=
  h.1

/-- The denominator-safe Chapter 5 secant condition carries the no-hit tail needed by the source
step-ratio argument. -/
theorem eventually_ne
    {D : Set (QuasiNewtonPoint n)}
    {F : QuasiNewtonPoint n → QuasiNewtonPoint n}
    {xStar : QuasiNewtonPoint n}
    {A : ScaledQuasiNewtonSetup F D}
    (h : HasDenominatorSafeSecantCondition F xStar A) :
    ∀ᶠ k in atTop, A.x k ≠ xStar :=
  h.2

end HasDenominatorSafeSecantCondition

end Chapter05Theorem544SecantCondition
