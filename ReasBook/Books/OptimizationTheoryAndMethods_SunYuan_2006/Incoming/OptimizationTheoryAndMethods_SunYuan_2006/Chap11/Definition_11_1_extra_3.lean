/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import SunYuanOptimizationTheoryMethods.Chapter08.Definition_8_2_1
import ReasLib.Optimization.LineSearch.FeasibleStep

universe u

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap11/Definition_11_1_extra_3.lean
Chapter11 Definition 11.1-extra-3: for a feasible point `x ∈ X` and a feasible direction
`d ∈ FD(x, X)`, a feasible point exact line search step is a positive feasible step `α` such that
`f (x + α • d)` is minimal among all positive feasible steps.
-/
#check (_root_.LineSearch.IsFeasibleExactStep :
  ∀ {E : Type u} [AddCommGroup E] [Module ℝ E], (E → ℝ) → Set E → E → E → ℝ → Prop)

#check (_root_.LineSearch.positiveFeasibleSteps :
  ∀ {E : Type u} [AddCommGroup E] [Module ℝ E], E → E → Set E → Set ℝ)

#check (_root_.LineSearch.mem_positiveFeasibleSteps_iff :
  ∀ {E : Type u} [AddCommGroup E] [Module ℝ E] (x d : E) (X : Set E) (α : ℝ),
    α ∈ LineSearch.positiveFeasibleSteps x d X ↔ 0 < α ∧ x + α • d ∈ X)

#check (_root_.LineSearch.isFeasibleExactStep_iff :
  ∀ {E : Type u} [AddCommGroup E] [Module ℝ E] (f : E → ℝ) (X : Set E) (x d : E) (α : ℝ),
    LineSearch.IsFeasibleExactStep f X x d α ↔
      IsFeasibleDirectionAt X x d ∧
        α ∈ LineSearch.positiveFeasibleSteps x d X ∧
          IsMinOn (fun a : ℝ ↦ f (x + a • d)) (LineSearch.positiveFeasibleSteps x d X) α)

#check (_root_.LineSearch.IsFeasibleExactStep.mem_base :
  ∀ {E : Type u} [AddCommGroup E] [Module ℝ E] {f : E → ℝ} {X : Set E} {x d : E} {α : ℝ},
    LineSearch.IsFeasibleExactStep f X x d α → x ∈ X)

#check (_root_.LineSearch.IsFeasibleExactStep.pos :
  ∀ {E : Type u} [AddCommGroup E] [Module ℝ E] {f : E → ℝ} {X : Set E} {x d : E} {α : ℝ},
    LineSearch.IsFeasibleExactStep f X x d α → 0 < α)

#check (_root_.LineSearch.IsFeasibleExactStep.add_smul_mem :
  ∀ {E : Type u} [AddCommGroup E] [Module ℝ E] {f : E → ℝ} {X : Set E} {x d : E} {α : ℝ},
    LineSearch.IsFeasibleExactStep f X x d α → x + α • d ∈ X)

#check (_root_.LineSearch.IsFeasibleExactStep.isMinOn :
  ∀ {E : Type u} [AddCommGroup E] [Module ℝ E] {f : E → ℝ} {X : Set E} {x d : E} {α : ℝ},
    LineSearch.IsFeasibleExactStep f X x d α →
      IsMinOn (fun a : ℝ ↦ f (x + a • d)) (LineSearch.positiveFeasibleSteps x d X) α)
