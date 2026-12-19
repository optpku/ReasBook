/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Order.Filter.Extr
import ReasLib.Optimization.LineSearch.DescentDirection

universe u

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap01/Definition_1_4_3.lean
On a complete real inner-product space, `d` is a descent direction of `f` at `x`
when `inner ℝ (gradient f x) d` is negative. This is equivalent to the textbook
criterion that `f` be differentiable at `x` with the same strict inequality:
mathlib's gradient is zero at a point of nondifferentiability. The predicate
is proof-irrelevant.
-/
#check (_root_.IsDescentDirectionAt :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E],
    (E → ℝ) → E → E → Prop)
