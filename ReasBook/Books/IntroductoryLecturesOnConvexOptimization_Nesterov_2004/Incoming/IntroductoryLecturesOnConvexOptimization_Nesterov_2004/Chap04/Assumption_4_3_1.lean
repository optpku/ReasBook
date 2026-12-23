/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Definition_1_4_16
import ReasLib.Optimization.SecondOrderSpan

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap04/Assumption_4_3_1.lean
Assumption 4.3.1. An iterative second-order scheme has genuine gradient and Hessian data at every
query and satisfies `x_k ∈ x₀ + Lin{𝒢_f(x₀), …, 𝒢_f(x_{k-1})}` for every `k ≥ 0`. The affine
condition at `k = 0` is automatic, and replacing `k` by `k + 1` gives the usual textbook indexing.
The direction set `𝒢_f(x)` is the closure of the convex hull of all solutions to
`[α I + (1 - α) ∇² f(x)] d = ∇ f(x)` for `α ∈ [0, 1]`. This set is defined by the same
equation at every point. Oracle validity is imposed on the sequence of queries, so on a `C²`
objective the predicate is exactly the textbook affine-span restriction. The equivalent
displacement condition is expressed by `isSecondOrderSpanSequence_iff`.
-/
#check (_root_.IsSecondOrderSpanSequence : (E → ℝ) → (ℕ → E) → Prop)
