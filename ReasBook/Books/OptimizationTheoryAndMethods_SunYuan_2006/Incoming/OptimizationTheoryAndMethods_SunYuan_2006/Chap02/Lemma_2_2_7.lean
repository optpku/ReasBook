/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import SunYuanOptimizationTheoryMethods.Chapter02.Lemma_2_2_6
import ReasLib.Analysis.Calculus.LineMap
import ReasLib.Optimization.LineSearch.Taylor
import ReasLib.Optimization.Optimality.LocalHessian
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Order.Filter.Extr

open Filter InnerProductSpace
open scoped Gradient

universe u

-- Domain sampling:
-- * core/canonical mathlib owners: `IsLocalMin`, `ContDiffOn ℝ 2 f s`, and
--   `StrongConvexOn s m f` for second-order convexity data on a set;
-- * nearby Chapter 2 bridge owner: `lineTaylorFormula_withIntegralHessianRemainder`, which uses
--   the same Hessian operator surface `fderiv ℝ (∇ f)` for local second-order estimates.
-- Primitive data here are the local minimizer, the local `C²` ball regularity, and the
-- one-sided Hessian quadratic bound needed for each estimate. The coordinate model `ℝⁿ`, the
-- positivity of `ε`, and the unused opposite-side Hessian bound are not primitive for these
-- three conclusions, so the public API is stated over the canonical real Hilbert-space owner
-- and only keeps the needed hypotheses.

#check (_root_.ReasLib.Optimization.Optimality.intervalIntegrable_hessian_along_segment :
  ∀ {Point : Type u} [NormedAddCommGroup Point] [InnerProductSpace ℝ Point] [CompleteSpace Point]
    (f : Point → ℝ) (xStar : Point) (ε : ℝ)
    (hC2 : ContDiffOn ℝ 2 f (Metric.ball xStar ε))
    {x : Point} (hx : x ∈ Metric.ball xStar ε),
    IntervalIntegrable
      (fun t : ℝ ↦
        inner ℝ (x - xStar)
          ((fderiv ℝ (∇ f) (xStar + t • (x - xStar))) (x - xStar)))
      MeasureTheory.volume 0 1)

#check (_root_.ReasLib.Optimization.Optimality.intervalIntegrable_weighted_hessian_along_segment :
  ∀ {Point : Type u} [NormedAddCommGroup Point] [InnerProductSpace ℝ Point] [CompleteSpace Point]
    (f : Point → ℝ) (xStar : Point) (ε : ℝ)
    (hC2 : ContDiffOn ℝ 2 f (Metric.ball xStar ε))
    {x : Point} (hx : x ∈ Metric.ball xStar ε),
    IntervalIntegrable
      (fun t : ℝ ↦
        (1 - t) *
          inner ℝ (x - xStar)
            ((fderiv ℝ (∇ f) (xStar + t • (x - xStar))) (x - xStar)))
      MeasureTheory.volume 0 1)

#check (_root_.ReasLib.Optimization.Optimality.value_sub_eq_integral_weighted_hessian :
  ∀ {Point : Type u} [NormedAddCommGroup Point] [InnerProductSpace ℝ Point] [CompleteSpace Point]
    (f : Point → ℝ) (xStar : Point) (ε : ℝ)
    (hMin : IsLocalMin f xStar)
    (hC2 : ContDiffOn ℝ 2 f (Metric.ball xStar ε))
    {x : Point} (hx : x ∈ Metric.ball xStar ε),
    f x - f xStar =
      ∫ t in (0 : ℝ)..1,
        (1 - t) *
          inner ℝ (x - xStar)
            ((fderiv ℝ (∇ f) (xStar + t • (x - xStar))) (x - xStar)))

#check (_root_.ReasLib.Optimization.Optimality.inner_gradient_eq_integral_hessian :
  ∀ {Point : Type u} [NormedAddCommGroup Point] [InnerProductSpace ℝ Point] [CompleteSpace Point]
    (f : Point → ℝ) (xStar : Point) (ε : ℝ)
    (hMin : IsLocalMin f xStar)
    (hC2 : ContDiffOn ℝ 2 f (Metric.ball xStar ε))
    {x : Point} (hx : x ∈ Metric.ball xStar ε),
    inner ℝ (∇ f x) (x - xStar) =
      ∫ t in (0 : ℝ)..1,
        inner ℝ (x - xStar)
          ((fderiv ℝ (∇ f) (xStar + t • (x - xStar))) (x - xStar)))

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap02/Lemma_2_2_7.lean
Chapter02 Lemma 2.2.7 gives lower and upper quadratic bounds for the value gap from a local
minimizer and a lower bound for the gradient norm, each from the corresponding one-sided
Hessian quadratic bound on a ball where the objective is twice continuously differentiable. -/
#check (_root_.ReasLib.Optimization.Optimality.value_sub_ge_of_hessian_lower_bound :
  ∀ {Point : Type u} [NormedAddCommGroup Point] [InnerProductSpace ℝ Point] [CompleteSpace Point]
    (f : Point → ℝ) (xStar : Point) (ε : ℝ)
    (hMin : IsLocalMin f xStar)
    (hC2 : ContDiffOn ℝ 2 f (Metric.ball xStar ε))
    (x : Point) (m : ℝ)
    (hLower :
      ∀ z ∈ Metric.ball xStar ε, ∀ y : Point,
        m * ‖y‖ ^ 2 ≤ inner ℝ y ((fderiv ℝ (∇ f) z) y))
    (hx : x ∈ Metric.ball xStar ε),
    (1 / 2 : ℝ) * m * ‖x - xStar‖ ^ 2 ≤ f x - f xStar)

#check (_root_.ReasLib.Optimization.Optimality.value_sub_le_of_hessian_upper_bound :
  ∀ {Point : Type u} [NormedAddCommGroup Point] [InnerProductSpace ℝ Point] [CompleteSpace Point]
    (f : Point → ℝ) (xStar : Point) (ε : ℝ)
    (hMin : IsLocalMin f xStar)
    (hC2 : ContDiffOn ℝ 2 f (Metric.ball xStar ε))
    (x : Point) (M : ℝ)
    (hUpper :
      ∀ z ∈ Metric.ball xStar ε, ∀ y : Point,
        inner ℝ y ((fderiv ℝ (∇ f) z) y) ≤ M * ‖y‖ ^ 2)
    (hx : x ∈ Metric.ball xStar ε),
    f x - f xStar ≤ (1 / 2 : ℝ) * M * ‖x - xStar‖ ^ 2)

#check (_root_.ReasLib.Optimization.Optimality.norm_gradient_ge_of_hessian_lower_bound :
  ∀ {Point : Type u} [NormedAddCommGroup Point] [InnerProductSpace ℝ Point] [CompleteSpace Point]
    (f : Point → ℝ) (xStar : Point) (ε : ℝ)
    (hMin : IsLocalMin f xStar)
    (hC2 : ContDiffOn ℝ 2 f (Metric.ball xStar ε))
    (x : Point) (m : ℝ)
    (hLower :
      ∀ z ∈ Metric.ball xStar ε, ∀ y : Point,
        m * ‖y‖ ^ 2 ≤ inner ℝ y ((fderiv ℝ (∇ f) z) y))
    (hx : x ∈ Metric.ball xStar ε),
    m * ‖x - xStar‖ ≤ ‖∇ f x‖)
