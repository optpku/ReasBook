/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Definition_1_10_18
import ReasLib.Analysis.Convex.ConstraintBarrier

open Set

universe u v

variable {α : Type u} [TopologicalSpace α]
variable {ι : Type v}

/-- The feasible set cut out by the continuous inequalities `f j x ≤ 0`. -/
def constraintSet (f : ι → C(α, ℝ)) : Set α :=
  inequality_feasible_set (fun j x ↦ f j x)

/-- Membership in `constraintSet f` means that every constraint value is nonpositive. -/
@[simp] theorem mem_constraintSet_iff
    (f : ι → C(α, ℝ)) {x : α} :
    x ∈ constraintSet f ↔ ∀ j : ι, f j x ≤ 0 :=
  mem_inequality_feasible_set (g := fun j x ↦ f j x)

/-- The strict feasible locus cut out by the same inequalities. -/
def strictConstraintSet (f : ι → C(α, ℝ)) : Set α :=
  strict_inequality_feasible_set (fun j x ↦ f j x)

/-- Membership in `strictConstraintSet f` means that every constraint value is strictly negative.
-/
@[simp] theorem mem_strictConstraintSet_iff
    (f : ι → C(α, ℝ)) {x : α} :
    x ∈ strictConstraintSet f ↔ ∀ j : ι, f j x < 0 :=
  mem_strict_inequality_feasible_set (g := fun j x ↦ f j x)

section FiniteIndex

variable [Finite ι]

/-- Every point satisfying all constraints strictly lies in the interior of the feasible set. -/
theorem strictConstraintSet_subset_interior_constraintSet
    (f : ι → C(α, ℝ)) :
    strictConstraintSet f ⊆ interior (constraintSet f) :=
  strict_inequality_feasible_set_subset_interior f

/-- The bridge hypothesis `interior (constraintSet f) ⊆ strictConstraintSet f` says exactly that
the chosen inequality presentation recovers the intrinsic interior of the feasible set. -/
theorem strictConstraintSet_eq_interior_constraintSet
    (f : ι → C(α, ℝ))
    (hinterior : interior (constraintSet f) ⊆ strictConstraintSet f) :
    strictConstraintSet f = interior (constraintSet f) :=
  strict_inequality_feasible_set_eq_interior f hinterior

end FiniteIndex

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap01/Proposition_1_10_17.lean
For a finite family of continuous inequality constraints, the strict-locus barrier formulas
restrict along the inclusion from the nonempty feasible interior. Their values tend to positive
infinity along interior sequences approaching the frontier, where some constraint slack vanishes.
-/
#check (_root_.logarithmicBarrier_isBarrierFunctionOn :
  ∀ {α : Type u} [TopologicalSpace α] {ι : Type v} [Finite ι]
    (f : ι → C(α, ℝ))
    (hinterior : interior (constraintSet f) ⊆ strictConstraintSet f),
    (interior (constraintSet f)).Nonempty → IsBarrierFunctionOn (constraintSet f)
      ((logarithmicBarrier f).comp (ContinuousMap.inclusion hinterior)))

#check (_root_.powerBarrier_isBarrierFunctionOn :
  ∀ {α : Type u} [TopologicalSpace α] {ι : Type v} [Finite ι]
    (f : ι → C(α, ℝ))
    (hinterior : interior (constraintSet f) ⊆ strictConstraintSet f),
    (interior (constraintSet f)).Nonempty → ∀ p : ℝ, 1 ≤ p → IsBarrierFunctionOn (constraintSet f)
      ((powerBarrier f p).comp (ContinuousMap.inclusion hinterior)))

#check (_root_.exponentialBarrier_isBarrierFunctionOn :
  ∀ {α : Type u} [TopologicalSpace α] {ι : Type v} [Finite ι]
    (f : ι → C(α, ℝ))
    (hinterior : interior (constraintSet f) ⊆ strictConstraintSet f),
    (interior (constraintSet f)).Nonempty → IsBarrierFunctionOn (constraintSet f)
      ((exponentialBarrier f).comp (ContinuousMap.inclusion hinterior)))
