/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import ReasLib.Optimization.Constraints.InequalityPenalty

-- Declarations for this item will be appended below by the statement pipeline.

open scoped BigOperators

universe u v

/- Primary domain: penalty functions for finite families of continuous inequality constraints.

Relevant owner declarations sampled before refining:
* `IsPenaltyFunction` in `Definition_1_10_14`
* `ReasLib.Optimization.Constraints.quadraticPenalty` in `InequalityPenalty`
* `ReasLib.Optimization.Constraints.nonsmoothPenalty` in `InequalityPenalty`
* the owner certificates
  `ReasLib.Optimization.Constraints.quadraticPenalty_isPenaltyFunction` and
  `ReasLib.Optimization.Constraints.nonsmoothPenalty_isPenaltyFunction` in `InequalityPenalty`

Best owner abstraction:
* core/canonical: `IsPenaltyFunction`

Primitive data:
* the finite family `constraints : ι → C(X, ℝ)` with `[Fintype ι]`

Derived API:
* the concrete penalties `ReasLib.Optimization.Constraints.quadraticPenalty constraints` and
  `ReasLib.Optimization.Constraints.nonsmoothPenalty constraints`
* their pointwise textbook formulas
  `ReasLib.Optimization.Constraints.quadraticPenalty_apply` and
  `ReasLib.Optimization.Constraints.nonsmoothPenalty_apply`
* their certification as penalty functions for the feasible set
  `inequality_feasible_set (fun j x ↦ constraints j x)`

Source/core/bridge triage:
* source-facing: Example 1.10.10, asserting that these two explicit positive-part sums are
  penalty functions for the same feasible set
* core/canonical: `IsPenaltyFunction`
* bridge/view: direct checks of the two penalty certificates

This file adds no new owner-level API: the concrete penalties, their textbook evaluation formulas,
and their certificates already live in the owner file, so keeping local duplicate
example theorems here would only duplicate that API. The source's Euclidean model is not used by
the owner declarations, so the example is stated at the same canonical ambient level as
`Definition_1_10_15`. -/

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap01/Example_1_10_10.lean
Example 1.10.10: the quadratic positive-part sum is the concrete owner
`ReasLib.Optimization.Constraints.quadraticPenalty constraints`. -/
#check (_root_.ReasLib.Optimization.Constraints.quadraticPenalty :
    ∀ {X : Type u} [TopologicalSpace X] {ι : Type v} [Fintype ι],
    (ι → C(X, ℝ)) → C(X, ℝ))

/- Example 1.10.10: pointwise, the quadratic penalty is the textbook sum
`x ↦ ∑ j, ((constraints j x)⁺)^2`. -/
#check (_root_.ReasLib.Optimization.Constraints.quadraticPenalty_apply :
    ∀ {X : Type u} [TopologicalSpace X] {ι : Type v} [Fintype ι],
    ∀ (constraints : ι → C(X, ℝ)) (x : X),
      ReasLib.Optimization.Constraints.quadraticPenalty constraints x =
        ∑ j : ι, ((constraints j x)⁺) ^ (2 : ℕ))

/- Example 1.10.10: the quadratic positive-part sum is a penalty for the feasible set cut out by
the constraints. -/
#check (_root_.ReasLib.Optimization.Constraints.quadraticPenalty_isPenaltyFunction :
    ∀ {X : Type u} [TopologicalSpace X] {ι : Type v} [Fintype ι],
    ∀ (constraints : ι → C(X, ℝ)),
      IsPenaltyFunction (inequality_feasible_set fun j x ↦ constraints j x)
        (ReasLib.Optimization.Constraints.quadraticPenalty constraints))

/- Example 1.10.10: the nonsmooth positive-part sum is the concrete owner
`ReasLib.Optimization.Constraints.nonsmoothPenalty constraints`. -/
#check (_root_.ReasLib.Optimization.Constraints.nonsmoothPenalty :
    ∀ {X : Type u} [TopologicalSpace X] {ι : Type v} [Fintype ι],
    (ι → C(X, ℝ)) → C(X, ℝ))

/- Example 1.10.10: pointwise, the nonsmooth penalty is the textbook sum
`x ↦ ∑ j, (constraints j x)⁺`. -/
#check (_root_.ReasLib.Optimization.Constraints.nonsmoothPenalty_apply :
    ∀ {X : Type u} [TopologicalSpace X] {ι : Type v} [Fintype ι],
    ∀ (constraints : ι → C(X, ℝ)) (x : X),
      ReasLib.Optimization.Constraints.nonsmoothPenalty constraints x =
        ∑ j : ι, (constraints j x)⁺)

/- Example 1.10.10: the nonsmooth positive-part sum is a penalty for the same feasible set. -/
#check (_root_.ReasLib.Optimization.Constraints.nonsmoothPenalty_isPenaltyFunction :
    ∀ {X : Type u} [TopologicalSpace X] {ι : Type v} [Fintype ι],
    ∀ (constraints : ι → C(X, ℝ)),
      IsPenaltyFunction (inequality_feasible_set fun j x ↦ constraints j x)
        (ReasLib.Optimization.Constraints.nonsmoothPenalty constraints))
