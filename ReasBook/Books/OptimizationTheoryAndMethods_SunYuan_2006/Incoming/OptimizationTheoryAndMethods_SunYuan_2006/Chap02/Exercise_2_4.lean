/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib
import ReasLib.Analysis.SpecialFunctions.GaussianExtrema

/- The quadratic interpolation exercise uses the objective
`t ↦ 1 - t * exp (-(t ^ 2))`. -/
#check (_root_.Real.oneSubMulExpNegSq : ℝ → ℝ)

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap02/Exercise_2_4.lean
Chapter02 Exercise 2.4. The objective attains its minimum on the closed unit interval
at `Real.sqrt 2 / 2`, expressed by the canonical predicate `IsMinOn`. -/
#check (_root_.Real.isMinOn_oneSubMulExpNegSq_unitInterval :
  IsMinOn Real.oneSubMulExpNegSq (Set.Icc (0 : ℝ) 1) (Real.sqrt 2 / 2))
