/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_3
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_1_7
import ReasLib.Analysis.Convex.WithTopFunction

open scoped WithTopConvexAnalysis

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Definition_3_19.lean
Definition 3.19 specializes positive homogeneity to the finite real part `withTopRealPart f`
on the effective domain `dom f` of an `ℝ ∪ {+∞}`-valued function. The effective domain is
closed under nonnegative scaling, and the finite real part scales with degree `p` there.
This specialization is used in the chapter's Euler and subgradient results (Theorems 3.1.21
and 3.26).

The textbook specifies `0 ≤ p`. The formal predicate accepts every real degree because
`Real.rpow (τ : ℝ) p` is defined for all `τ : NNReal` and `p : ℝ`. Results that use
`0 ≤ p` may assume it separately. -/
#check (@_root_.WithTopConvexAnalysis.IsPositivelyHomogeneous.{u} :
  ∀ {E : Type u} [SMul NNReal E], ℝ → (E → WithTop ℝ) → Prop)

#check (@_root_.WithTopConvexAnalysis.IsPositivelyHomogeneous.iff_on.{u} :
  ∀ {E : Type u} [SMul NNReal E] {p : ℝ} {f : E → WithTop ℝ},
    WithTopConvexAnalysis.IsPositivelyHomogeneous p f ↔
      IsPositivelyHomogeneousOn p (dom f) (withTopRealPart f))

#check (@_root_.WithTopConvexAnalysis.IsPositivelyHomogeneous.smul_mem.{u} :
  ∀ {E : Type u} [SMul NNReal E] {p : ℝ} {f : E → WithTop ℝ},
    WithTopConvexAnalysis.IsPositivelyHomogeneous p f →
      ∀ {x : E}, x ∈ dom f → ∀ (τ : NNReal), τ • x ∈ dom f)

#check (@_root_.WithTopConvexAnalysis.IsPositivelyHomogeneous.map_smul.{u} :
  ∀ {E : Type u} [SMul NNReal E] {p : ℝ} {f : E → WithTop ℝ},
    WithTopConvexAnalysis.IsPositivelyHomogeneous p f →
      ∀ {x : E}, x ∈ dom f → ∀ (τ : NNReal),
        withTopRealPart f (τ • x) = Real.rpow (τ : ℝ) p • withTopRealPart f x)
