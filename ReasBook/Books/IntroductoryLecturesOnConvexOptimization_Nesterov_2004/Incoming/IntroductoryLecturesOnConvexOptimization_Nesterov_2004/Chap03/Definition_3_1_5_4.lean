/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_1_5
import ReasLib.Analysis.Convex.Subdifferential.WithTop

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Definition_3_1_5_4.lean
Definition 3.1.5.4 takes the intersection of the pointwise subdifferentials of `f` over
all `x ∈ X`. The textbook states the definition on `ℝⁿ`; the same construction uses
the pointwise subdifferential on any real inner-product space with the instances below.
The scoped notation `∂̂ f(X)` serves both extended-real-valued and real-valued objectives. -/
#check (@_root_.commonRegularSubdifferential :
  ∀ {V : Type u} [SeminormedAddCommGroup V] [InnerProductSpace ℝ V],
    (V → WithTop ℝ) → Set V → Set V)

#check (@_root_.mem_commonRegularSubdifferential_iff :
  ∀ {V : Type u} [SeminormedAddCommGroup V] [InnerProductSpace ℝ V]
    {f : V → WithTop ℝ} {X : Set V} {g : V},
    g ∈ commonRegularSubdifferential f X ↔
      ∀ x ∈ X, g ∈ WithTopConvexAnalysis.subdifferential f x)

#check (@_root_.commonRegularSubdifferential_subset_subdifferential :
  ∀ {V : Type u} [SeminormedAddCommGroup V] [InnerProductSpace ℝ V]
    {f : V → WithTop ℝ} {X : Set V} {x : V}, x ∈ X →
      commonRegularSubdifferential f X ⊆ WithTopConvexAnalysis.subdifferential f x)

#check (@_root_.commonRegularSubdifferentialOn :
  ∀ {V : Type u} [SeminormedAddCommGroup V] [InnerProductSpace ℝ V],
    Set V → (V → ℝ) → Set V)

#check (@_root_.mem_commonRegularSubdifferentialOn_iff :
  ∀ {V : Type u} [SeminormedAddCommGroup V] [InnerProductSpace ℝ V]
    {X : Set V} {f : V → ℝ} {g : V},
    g ∈ commonRegularSubdifferentialOn X f ↔
      ∀ x ∈ X, ∀ y : V, f y ≥ f x + inner ℝ g (y - x))
