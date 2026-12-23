/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import SunYuanOptimizationTheoryMethods.Chapter03.Theorem_3_6_2
import ReasLib.Analysis.Calculus.FDeriv.Inverse

open scoped Topology

universe u

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap03/Assumption_3_6_extra_1.lean
In Sun and Yuan's Chapter 3.6, assumptions (A1)–(A3) for the nonlinear equation `F x = 0`
say that there is a point `xStar` such that (A1) `F xStar = 0`, (A2) `F` is continuously
differentiable on a neighborhood of `xStar`, and (A3) `fderiv ℝ F xStar` is invertible.
Together these conditions are equivalent to the existence of a regular zero. -/
#check (_root_.exists_isRegularZero_iff :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : E → E),
    (∃ xStar : E, IsRegularZero F xStar) ↔
      ∃ xStar : E,
        F xStar = 0 ∧
          (∃ s ∈ nhds xStar, ContDiffOn ℝ 1 F s) ∧
          (fderiv ℝ F xStar).IsInvertible)
