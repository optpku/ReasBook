/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat

universe u

variable {State : Type u}

/- At a fixed accuracy `ε`, an `ε`-stopping rule for a black-box method is the set of
informational states in which the method stops. The ambient method or problem data supplies
the accuracy and the positivity witness `0 < ε`. The accepted-state set has type `Set State`.

In `Algorithm_1_2_10.lean`, `GeneralIterativeScheme.shouldStop` stores this rule as
`Set (Set (Query × Answer))`, and `GeneralIterativeScheme.HaltsAt` uses membership in that set. -/

#check (Set State : Type u)

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap01/Definition_1_2_3.lean
Definition 1.2.3. Set-builder membership evaluates the stopping predicate at the given state. -/
#check (Set.mem_setOf : ∀ {x : State} {p : State → Prop}, x ∈ {y | p y} ↔ p x)
