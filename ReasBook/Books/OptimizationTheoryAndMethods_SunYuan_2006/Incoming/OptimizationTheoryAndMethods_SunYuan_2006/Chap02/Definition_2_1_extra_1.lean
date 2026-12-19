/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Algebra.Module.Basic
import Mathlib.Data.Real.Basic
import SunYuanOptimizationTheoryMethods.Chapter01.Definition_1_4_3

import ReasLib.Optimization.LineSearch.Profile
import ReasLib.Optimization.LineSearch.ProfileDeriv
import ReasLib.Optimization.LineSearch.DescentDirection
import ReasLib.Optimization.LineSearch.Step

universe u

-- `IsMinOn` is the canonical mathlib minimizer owner for line-search subproblems.
-- The search profile only needs addition and scalar multiplication.

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap02/Definition_2_1_extra_1.lean
Chapter02 Definition 2.1-extra-1 (1): the one-dimensional objective associated to the
search ray from `x` in direction `d` is the function `α ↦ f (x + α • d)`. -/
#check (_root_.LineSearch.profile :
  ∀ {E : Type u} [Add E] [SMul ℝ E], (E → ℝ) → E → E → ℝ → ℝ)

/- Chapter02 Definition 2.1-extra-1 (2): a line-search step from `x` along the
direction `d` is a positive step size `α` whose one-dimensional objective value
strictly decreases from `α = 0` to `α`. -/
#check (_root_.IsLineSearchStep :
  ∀ {E : Type u} [Add E] [SMul ℝ E], (E → ℝ) → E → E → ℝ → Prop)

/- Chapter02 Definition 2.1-extra-1 (3): an exact line-search step from `x`
along `d` is a step size `α` at which the profile attains its minimum on `Set.Ioi 0`,
with strict descent from `α = 0`. -/
#check (_root_.IsExactLineSearchStep :
  ∀ {E : Type u} [Add E] [SMul ℝ E], (E → ℝ) → E → E → ℝ → Prop)

/- Chapter02 Definition 2.1-extra-1 (4): an inexact line-search step from `x` along `d`
is a positive step size `α` that gives strict descent from `α = 0` and whose
achieved decrease is accepted by the predicate `acceptable`. -/
#check (_root_.IsInexactLineSearchStep :
  ∀ {E : Type u} [Add E] [SMul ℝ E], (ℝ → Prop) → (E → ℝ) → E → E → ℝ → Prop)

variable {E : Type u}

/-- The objective restricted to the search ray from `x` in direction `d`. -/
abbrev lineSearchObjective [Add E] [SMul ℝ E] (f : E → ℝ) (x d : E) : ℝ → ℝ :=
  fun α ↦ f (x + α • d)

/-- Evaluating `lineSearchObjective f x d` at `α` gives `f (x + α • d)`. -/
theorem lineSearchObjective_apply [Add E] [SMul ℝ E] (f : E → ℝ) (x d : E) (α : ℝ) :
    lineSearchObjective f x d α = f (x + α • d) :=
  LineSearch.profile_apply f x d α

/-- Evaluating `lineSearchObjective f x d` at `0` recovers the base value `f x`. -/
theorem lineSearchObjective_zero [AddZeroClass E] [SMulWithZero ℝ E] (f : E → ℝ) (x d : E) :
    lineSearchObjective f x d 0 = f x :=
  LineSearch.profile_zero f x d
