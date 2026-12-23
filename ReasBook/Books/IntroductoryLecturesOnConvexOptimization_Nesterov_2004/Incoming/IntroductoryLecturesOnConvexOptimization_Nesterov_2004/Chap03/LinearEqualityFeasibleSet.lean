/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Optimization.Constraints.FeasibleSet

universe u v

/- The linear-equality feasible-set owner belongs to the chapter's affine linear-constraint
domain.

Relevant sampled declarations:
* `Set.preimage`
* `LinearMap.ker`
* `Set.univ`

Best owner abstraction:
* `linearEqualityFeasibleSet Q A b`

Primitive data:
* an ambient set `Q`
* a linear map `A`
* a right-hand side `b`

Derived API:
* `mem_linearEqualityFeasibleSet_iff`

This file isolates the primitive feasible-set owner from theorem files that develop richer
subgradient or optimality APIs. The owner itself only needs the intrinsic real-module structure on
the ambient and codomain spaces, so downstream Euclidean or matrix statements specialize to it
directly instead of rebuilding a coordinate-level duplicate.
-/

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/LinearEqualityFeasibleSet.lean
The feasible set for an ambient constraint and a prescribed value of a real linear map. -/
#check (@_root_.linearEqualityFeasibleSet :
  ∀ {E : Type u} {Λ : Type v} [AddCommMonoid E] [Module ℝ E]
    [AddCommMonoid Λ] [Module ℝ Λ], (Q : Set E) → (A : E →ₗ[ℝ] Λ) → (b : Λ) → Set E)

#check (@_root_.mem_linearEqualityFeasibleSet_iff :
  ∀ {E : Type u} {Λ : Type v} [AddCommMonoid E] [Module ℝ E]
    [AddCommMonoid Λ] [Module ℝ Λ] {Q : Set E} {A : E →ₗ[ℝ] Λ} {b : Λ} {x : E},
    x ∈ _root_.linearEqualityFeasibleSet Q A b ↔ x ∈ Q ∧ A x = b)
