/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Definition_1_10_14
import ReasLib.Optimization.Constraints.InequalityPenalty

open scoped BigOperators

universe u v

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap01/Definition_1_10_15.lean
Definition 1.10.15. For finitely many continuous inequality constraints, the quadratic
penalty sums the squares of the positive parts and the nonsmooth penalty sums the positive
parts themselves. Both maps vanish exactly where every constraint is nonpositive.
-/
#check (_root_.ReasLib.Optimization.Constraints.quadraticPenalty :
    ∀ {X : Type u} [TopologicalSpace X] {ι : Type v} [Fintype ι],
    (ι → C(X, ℝ)) → C(X, ℝ))

#check (_root_.ReasLib.Optimization.Constraints.quadraticPenalty_apply :
    ∀ {X : Type u} [TopologicalSpace X] {ι : Type v} [Fintype ι],
    ∀ (constraints : ι → C(X, ℝ)) (x : X),
      ReasLib.Optimization.Constraints.quadraticPenalty constraints x =
        ∑ j : ι, ((constraints j x)⁺) ^ (2 : ℕ))

#check (_root_.ReasLib.Optimization.Constraints.quadraticPenalty_isPenaltyFunction :
    ∀ {X : Type u} [TopologicalSpace X] {ι : Type v} [Fintype ι],
    ∀ (constraints : ι → C(X, ℝ)),
      IsPenaltyFunction (inequality_feasible_set fun j x ↦ constraints j x)
        (ReasLib.Optimization.Constraints.quadraticPenalty constraints))

#check (_root_.ReasLib.Optimization.Constraints.nonsmoothPenalty :
    ∀ {X : Type u} [TopologicalSpace X] {ι : Type v} [Fintype ι],
    (ι → C(X, ℝ)) → C(X, ℝ))

#check (_root_.ReasLib.Optimization.Constraints.nonsmoothPenalty_apply :
    ∀ {X : Type u} [TopologicalSpace X] {ι : Type v} [Fintype ι],
    ∀ (constraints : ι → C(X, ℝ)) (x : X),
      ReasLib.Optimization.Constraints.nonsmoothPenalty constraints x =
        ∑ j : ι, (constraints j x)⁺)

#check (_root_.ReasLib.Optimization.Constraints.nonsmoothPenalty_isPenaltyFunction :
    ∀ {X : Type u} [TopologicalSpace X] {ι : Type v} [Fintype ι],
    ∀ (constraints : ι → C(X, ℝ)),
      IsPenaltyFunction (inequality_feasible_set fun j x ↦ constraints j x)
        (ReasLib.Optimization.Constraints.nonsmoothPenalty constraints))
