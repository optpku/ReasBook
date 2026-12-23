/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Optimization.Problems.StructuredObjective

universe u v

variable {E₁ : Type u} {E₂ : Type v}
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap06/Definition_6_6.lean
Definition 6.6 [Chapter6_1.json:11] uses the saddle payoff
`Ψ(x, u) = \hat f(x) + ⟪A x, u⟫ - \hat φ(u)` on `Q₁ × Q₂` to define the primal and adjoint
objectives and the optimal values `f^*` and `f_*`. The model is evaluated on `Q₁`
by its named primal objective.
-/
#check (_root_.StructuredObjectiveModel :
  ∀ (E₁ : Type u) (E₂ : Type v)
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂], Type (max u v))

#check (_root_.StructuredObjectiveModel.maximand :
  (problem : StructuredObjectiveModel E₁ E₂) → problem.primalSet → problem.dualSet → ℝ)

#check (_root_.StructuredObjectiveModel.saddleFunction :
  (problem : StructuredObjectiveModel E₁ E₂) → problem.primalSet → problem.dualSet → ℝ)

#check (_root_.StructuredObjectiveModel.saddleFunction_apply :
  ∀ (problem : StructuredObjectiveModel E₁ E₂) (x : problem.primalSet) (u : problem.dualSet),
    problem.saddleFunction x u =
      problem.smoothPart x + problem.linearMap x u - problem.dualPenalty u)

#check (_root_.StructuredObjectiveModel.objective :
  (problem : StructuredObjectiveModel E₁ E₂) → problem.primalSet → EReal)

#check (_root_.StructuredObjectiveModel.objective_apply :
  ∀ (problem : StructuredObjectiveModel E₁ E₂) (x : problem.primalSet),
    problem.objective x =
      sSup (Set.range fun u : problem.dualSet ↦ (problem.saddleFunction x u : EReal)))

#check (_root_.StructuredObjectiveModel.primalOptimalValue :
  StructuredObjectiveModel E₁ E₂ → EReal)

#check (_root_.StructuredObjectiveModel.adjointObjective :
  (problem : StructuredObjectiveModel E₁ E₂) → problem.dualSet → EReal)

#check (_root_.StructuredObjectiveModel.adjointOptimalValue :
  StructuredObjectiveModel E₁ E₂ → EReal)

#check (_root_.StructuredObjectiveModel.primalOptimalValue_eq_saddle_form :
  ∀ (problem : StructuredObjectiveModel E₁ E₂),
    problem.primalOptimalValue =
      sInf (Set.range fun x : problem.primalSet ↦
        sSup (Set.range fun u : problem.dualSet ↦ (problem.saddleFunction x u : EReal))))

#check (_root_.StructuredObjectiveModel.adjointObjective_apply :
  ∀ (problem : StructuredObjectiveModel E₁ E₂) (u : problem.dualSet),
    problem.adjointObjective u =
      sInf (Set.range fun x : problem.primalSet ↦ (problem.saddleFunction x u : EReal)))

#check (_root_.StructuredObjectiveModel.adjointOptimalValue_def :
  ∀ (problem : StructuredObjectiveModel E₁ E₂),
    problem.adjointOptimalValue = sSup (Set.range problem.adjointObjective))
