/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import SunYuanOptimizationTheoryMethods.Chapter05.Definition_5_1_extra_4

universe u

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap05/Definition_5_1_extra_7.lean
Chapter05 Definition 5.1-extra-7: the explicit PSB matrix is the previously introduced owner
`symmetrizedBroydenLimit`. -/
#check (_root_.symmetrizedBroydenLimit :
  ∀ {ι : Type u} [Fintype ι] [DecidableEq ι],
    Matrix ι ι ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → Matrix ι ι ℝ)
