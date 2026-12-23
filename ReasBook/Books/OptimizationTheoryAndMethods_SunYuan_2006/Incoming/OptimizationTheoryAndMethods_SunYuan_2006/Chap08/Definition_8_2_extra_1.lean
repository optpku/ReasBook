/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import SunYuanOptimizationTheoryMethods.Chapter01.Definition_1_4_3
import ReasLib.Optimization.LineSearch.DescentDirection

universe u

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap08/Definition_8_2_extra_1.lean
Chapter08 Definition 8.2-extra-1 presents the set of all descent directions of `f`
at `xStar`, using `IsDescentDirectionAt` as its membership predicate.
-/
#check (_root_.descentDirections :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E],
    (E → ℝ) → E → Set E)

#check (_root_.mem_descentDirections_iff :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (xStar d : E),
    d ∈ descentDirections f xStar ↔ inner ℝ d (gradient f xStar) < 0)
