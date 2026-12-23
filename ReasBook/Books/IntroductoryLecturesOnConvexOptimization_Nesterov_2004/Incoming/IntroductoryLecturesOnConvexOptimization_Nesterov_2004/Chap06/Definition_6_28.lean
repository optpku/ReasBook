/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap06.Definition_6_6
import ReasLib.Optimization.Problems.StructuredObjective

universe u v

variable {E₁ : Type u} {E₂ : Type v}
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap06/Definition_6_28.lean
Definition 6.28 [Chapter6_1.json:65] augments the structured objective data of Definition 6.6
with finite-dimensional real ambient spaces and nonempty primal and dual feasible sets.
The inherited data consists of bounded closed convex sets `Q₁ ⊆ E₁` and `Q₂ ⊆ E₂`,
continuous convex terms `\hat f` on `Q₁` and `\hat φ` on `Q₂`, and a continuous linear map
`A : E₁ → E₂*`. The primal and adjoint objectives and their optimal values `f^*` and `f_*`
use the inherited extended-real infimum and supremum formulas. When the outer extrema are
attained and finite, the optimal values agree with the corresponding minimum and maximum.
-/
#check (_root_.PrimalDualObjectiveModel :
  ∀ (E₁ : Type u) (E₂ : Type v)
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂], Type (max u v))

section

variable [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂]

/- The parent projection recovers the underlying structured objective model. -/
#check (_root_.PrimalDualObjectiveModel.toStructuredObjectiveModel :
  PrimalDualObjectiveModel E₁ E₂ → StructuredObjectiveModel E₁ E₂)

#check (_root_.PrimalDualObjectiveModel.primalSet_nonempty :
  ∀ (problem : PrimalDualObjectiveModel E₁ E₂), problem.primalSet.Nonempty)

#check (_root_.PrimalDualObjectiveModel.dualSet_nonempty :
  ∀ (problem : PrimalDualObjectiveModel E₁ E₂), problem.dualSet.Nonempty)

end

/- The primal objective of Definition 6.28 is the inherited Chapter 6 owner function. -/
#check (_root_.StructuredObjectiveModel.objective :
  (problem : StructuredObjectiveModel E₁ E₂) → problem.primalSet → EReal)

/- The primal optimal value `f^*` is the inherited outer infimum of the primal objective. -/
#check (_root_.StructuredObjectiveModel.primalOptimalValue :
  StructuredObjectiveModel E₁ E₂ → EReal)

/- The adjoint objective `φ` of Definition 6.28 is the inherited Chapter 6 dual objective. -/
#check (_root_.StructuredObjectiveModel.adjointObjective :
  (problem : StructuredObjectiveModel E₁ E₂) → problem.dualSet → EReal)

/- The adjoint optimal value `f_*` is the inherited outer supremum of the adjoint objective. -/
#check (_root_.StructuredObjectiveModel.adjointOptimalValue :
  StructuredObjectiveModel E₁ E₂ → EReal)

/- The textbook saddle formula for the primal objective is the inherited owner theorem. -/
#check (_root_.StructuredObjectiveModel.objective_apply :
  ∀ (problem : StructuredObjectiveModel E₁ E₂) (x : problem.primalSet),
    problem.objective x =
      sSup (Set.range fun u : problem.dualSet ↦ (problem.saddleFunction x u : EReal)))

/- The textbook outer primal value is the inherited infimum of the saddle-form objective. -/
#check (_root_.StructuredObjectiveModel.primalOptimalValue_eq_saddle_form :
  ∀ (problem : StructuredObjectiveModel E₁ E₂),
    problem.primalOptimalValue =
      sInf (Set.range fun x : problem.primalSet ↦
        sSup (Set.range fun u : problem.dualSet ↦ (problem.saddleFunction x u : EReal))))

/- The textbook formula for the adjoint objective is the inherited owner theorem. -/
#check (_root_.StructuredObjectiveModel.adjointObjective_apply :
  ∀ (problem : StructuredObjectiveModel E₁ E₂) (u : problem.dualSet),
    problem.adjointObjective u =
      sInf (Set.range fun x : problem.primalSet ↦ (problem.saddleFunction x u : EReal)))

/- The adjoint optimal value is the inherited outer supremum of the adjoint objective. -/
#check (_root_.StructuredObjectiveModel.adjointOptimalValue_def :
  ∀ (problem : StructuredObjectiveModel E₁ E₂),
    problem.adjointOptimalValue = sSup (Set.range problem.adjointObjective))
