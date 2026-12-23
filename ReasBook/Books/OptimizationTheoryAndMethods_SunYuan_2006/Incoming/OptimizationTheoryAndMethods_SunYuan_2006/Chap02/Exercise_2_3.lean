/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import Mathlib
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Order.Filter.Extr
import ReasLib.Data.Nat.Fib
import SunYuanOptimizationTheoryMethods.Chapter02.Definition_2_5_extra_1
import ReasLib.Optimization.LineSearch.GoldenSection
import ReasLib.Optimization.LineSearch.Benchmark
import ReasLib.Optimization.LineSearch.ArmijoBacktracking

open Set

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap02/Exercise_2_3.lean
Chapter02 Exercise 2.3 (1): under the explicit tie convention that equal `φ`-values allow
either candidate subinterval to be kept, a retained interval after the first `0.618` step for
`φ(t) = Real.exp (-t) + Real.exp t` on `[-1, 1]` is exactly one of the two explicit subintervals
determined by the trial points `2 - Real.sqrt 5` and `Real.sqrt 5 - 2`. -/
#check (_root_.LineSearch.expAddExpNeg_goldenRetainedInterval_iff : ∀ I : Set ℝ,
    ((LineSearch.expAddExpNeg LineSearch.goldenLeftProbe ≤
          LineSearch.expAddExpNeg LineSearch.goldenRightProbe ∧
        I = LineSearch.goldenLeftInterval) ∨
      (LineSearch.expAddExpNeg LineSearch.goldenRightProbe ≤
          LineSearch.expAddExpNeg LineSearch.goldenLeftProbe ∧
        I = LineSearch.goldenRightInterval)) ↔
      I = LineSearch.goldenLeftInterval ∨
        I = LineSearch.goldenRightInterval)

#check (_root_.LineSearch.expAddExpNeg : ℝ → ℝ)
#check (_root_.LineSearch.expAddExpNegDeriv : ℝ → ℝ)
#check (_root_.LineSearch.goldenLeftProbe : ℝ)
#check (_root_.LineSearch.goldenRightProbe : ℝ)
#check (_root_.LineSearch.goldenLeftInterval : Set ℝ)
#check (_root_.LineSearch.goldenRightInterval : Set ℝ)
#check (_root_.LineSearch.goldenLeftProbe_eq_neg_rightProbe :
  LineSearch.goldenLeftProbe = -LineSearch.goldenRightProbe)
#check (_root_.LineSearch.goldenRightProbe_nonneg :
  0 ≤ LineSearch.goldenRightProbe)
#check (_root_.LineSearch.goldenRightProbe_le_one :
  LineSearch.goldenRightProbe ≤ 1)
#check (_root_.LineSearch.neg_one_le_goldenLeftProbe :
  (-1 : ℝ) ≤ LineSearch.goldenLeftProbe)
#check (_root_.LineSearch.goldenLeftProbe_nonpos :
  LineSearch.goldenLeftProbe ≤ 0)
#check (_root_.LineSearch.zero_mem_goldenLeftInterval :
  (0 : ℝ) ∈ LineSearch.goldenLeftInterval)
#check (_root_.LineSearch.zero_mem_goldenRightInterval :
  (0 : ℝ) ∈ LineSearch.goldenRightInterval)
#check (_root_.LineSearch.goldenLeftInterval_subset :
  LineSearch.goldenLeftInterval ⊆ Icc (-1 : ℝ) 1)
#check (_root_.LineSearch.goldenRightInterval_subset :
  LineSearch.goldenRightInterval ⊆ Icc (-1 : ℝ) 1)
#check (_root_.LineSearch.expAddExpNeg_goldenProbeValues_eq :
  LineSearch.expAddExpNeg LineSearch.goldenLeftProbe =
      LineSearch.expAddExpNeg LineSearch.goldenRightProbe)
#check (_root_.LineSearch.two_le_expAddExpNeg : ∀ t : ℝ, 2 ≤ LineSearch.expAddExpNeg t)
#check (_root_.LineSearch.expAddExpNeg_zero :
  LineSearch.expAddExpNeg 0 = 2)
#check (_root_.LineSearch.expAddExpNeg_isMinOn_goldenLeftInterval :
  IsMinOn LineSearch.expAddExpNeg LineSearch.goldenLeftInterval 0)
#check (_root_.LineSearch.expAddExpNeg_isMinOn_goldenRightInterval :
  IsMinOn LineSearch.expAddExpNeg LineSearch.goldenRightInterval 0)

-- The Fibonacci clause checks the shared shifted sequence and its recurrence.

/- Chapter02 Exercise 2.3 (2): the Fibonacci method on `[-1, 1]` requires a prescribed stage
budget or final interval tolerance, and the source exercise does not specify either quantity.
The checks record the shifted Fibonacci sequence `Nat.fibSucc` and its recurrence.
The intended minimizer statement is
`IsMinOn LineSearch.expAddExpNeg (Icc (-1 : ℝ) 1) 0`.
-/
#check (_root_.Nat.fibSucc : ℕ → ℕ)
#check (_root_.Nat.fibSucc_recurrence : ∀ k : ℕ, 1 ≤ k →
  Nat.fibSucc (k + 1) = Nat.fibSucc k + Nat.fibSucc (k - 1))
#check (_root_.LineSearch.expAddExpNeg_isMinOn_Icc :
  IsMinOn LineSearch.expAddExpNeg (Icc (-1 : ℝ) 1) 0)

section

variable (t0 β ρ τ : ℝ) (m mk : ℕ)

/- Chapter02 Exercise 2.3 (3): for a starting point `t0` and Armijo parameters `β`, `ρ`, `τ`,
the Chapter 2 Armijo owner specializes to the one-dimensional sufficient-decrease inequality for
`LineSearch.expAddExpNeg` at the geometric trial point `t0 + (β ^ m) * τ`. -/
#check (_root_.armijoAcceptsAtExponent_unitDirection_iff :
    armijoAcceptsAtExponent LineSearch.expAddExpNeg t0 (1 : ℝ)
        (LineSearch.expAddExpNegDeriv t0) β ρ τ m ↔
      LineSearch.expAddExpNeg t0 -
        LineSearch.expAddExpNeg (t0 + (β ^ m) * τ) ≥
          -(ρ * (β ^ m) * τ * LineSearch.expAddExpNegDeriv t0))

/- The canonical least-index Armijo owner for `LineSearch.expAddExpNeg` is equivalent to
the parameter bounds together with the least accepted exponent for the one-dimensional
sufficient-decrease inequality from `armijoAcceptsAtExponent_unitDirection_iff`. -/
#check (_root_.isArmijoIndex_unitDirection_iff_isLeastAcceptedExponent :
    IsArmijoIndex LineSearch.expAddExpNeg t0 (1 : ℝ)
      (LineSearch.expAddExpNegDeriv t0) β ρ τ mk ↔
      ArmijoParameters β ρ τ ∧
        IsLeast
          {m : ℕ |
            LineSearch.expAddExpNeg t0 -
              LineSearch.expAddExpNeg (t0 + (β ^ m) * τ) ≥
                -(ρ * (β ^ m) * τ * LineSearch.expAddExpNegDeriv t0)} mk)

end
