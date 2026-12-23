/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import SunYuanOptimizationTheoryMethods.Chapter02.Definition_2_1_extra_1
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import ReasLib.Optimization.LineSearch.PolynomialInterpolation

universe u

-- Polynomial interpolation adds a source-facing bridge between the existing
-- line-search objective owner `lineSearchObjective` and the canonical
-- polynomial/minimizer APIs. The minimizer surface itself remains the
-- canonical `IsMinOn` owner from mathlib.

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap02/Definition_2_4_extra_1.lean
Chapter02 Definition 2.4-extra-1.
Interpolation methods for line search approximate `lineSearchObjective f x d` on the current
bracketing interval by fitting a quadratic or cubic `Polynomial ℝ` to known sampled data,
choose a new `α` that minimizes the polynomial model on that bracket, and then reduce the
bracketing interval by comparing the new `α` with the previously known points.

The source does not define one single algorithmic owner, but it does use a reusable notion:
a polynomial model whose values agree with the line-search objective at finitely many sampled
step sizes. Choosing a minimizer of that model on the current bracket then remains the canonical
surface `IsMinOn (fun t ↦ p.eval t) (Set.Icc a b) α`.
-/
#check (@_root_.LineSearch.InterpolatesOn :
  ∀ {E : Type u} [Add E] [SMul ℝ E], (E → ℝ) → E → E → Polynomial ℝ → Finset ℝ → Prop)

#check (@_root_.LineSearch.InterpolatesOn.eval_eq :
  ∀ {E : Type u} [Add E] [SMul ℝ E]
    {f : E → ℝ} {x d : E} {p : Polynomial ℝ} {samplePoints : Finset ℝ},
    LineSearch.InterpolatesOn f x d p samplePoints →
      ∀ {α : ℝ}, α ∈ samplePoints → p.eval α = LineSearch.profile f x d α)

#check (@_root_.LineSearch.interpolatesOn_iff :
  ∀ {E : Type u} [Add E] [SMul ℝ E] (f : E → ℝ) (x d : E)
    (p : Polynomial ℝ) (samplePoints : Finset ℝ),
    LineSearch.InterpolatesOn f x d p samplePoints ↔
      ∀ ⦃α : ℝ⦄, α ∈ samplePoints → p.eval α = f (x + α • d))
