/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import ReasLib.Optimization.LineSearch.QuadraticInterpolation

/-! # Sun–Yuan, Algorithm 2.4.2. Three-point quadratic interpolation -/

#check @_root_.quadraticInterpolationStepDenominator
#check @_root_.quadraticInterpolationStepNumerator
#check @_root_.quadraticInterpolationStep
#check @_root_.quadraticInterpolationSequence
#check @_root_.quadraticInterpolationSequence_zero
#check @_root_.quadraticInterpolationSequence_one
#check @_root_.quadraticInterpolationSequence_two
#check @_root_.quadraticInterpolationSequence_step_eq
#check @_root_.QuadraticInterpolationThreePointBracket
#check @_root_.QuadraticInterpolationThreePointBracket.interpolationPoint
#check @_root_.QuadraticInterpolationThreePointBracket.α1_lt_α3
#check @_root_.QuadraticInterpolationThreePointBracket.rightKeepMiddle
#check @_root_.QuadraticInterpolationThreePointBracket.rightUseInterpolationPoint
#check @_root_.QuadraticInterpolationThreePointBracket.leftKeepMiddle
#check @_root_.QuadraticInterpolationThreePointBracket.leftUseInterpolationPoint
#check @_root_.QuadraticInterpolationThreePointBracketUpdate
#check @_root_.QuadraticInterpolationThreePointStepResult
#check @_root_.QuadraticInterpolationThreePointBracket.step
#check @_root_.QuadraticInterpolationThreePointBracket.step_eq_retry_iff
#check @_root_.QuadraticInterpolationThreePointBracket.step_eq_stop_iff
#check @_root_.QuadraticInterpolationThreePointBracket.step_eq_continueWith_iff
