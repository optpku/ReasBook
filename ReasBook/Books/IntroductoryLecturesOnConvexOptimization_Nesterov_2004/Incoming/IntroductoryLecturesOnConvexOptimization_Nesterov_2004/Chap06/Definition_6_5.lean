/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap06.Definition_6_6

universe u v

variable {E₁ : Type u} {E₂ : Type v}
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]

/- Definition 6.5 lies in the chapter's structured primal-dual convex-objective domain.

The Definition 6.6 bridge imports the shared `StructuredObjectiveModel` API. The model
records boundedness, closedness, and convexity of the primal and dual feasible sets,
continuity and convexity of `smoothPart` and `dualPenalty` on their respective sets, and
the continuous linear map `linearMap`. Its derived API includes
`StructuredObjectiveModel.maximand`, the named objective `problem.objective` on
`problem.primalSet`, and the textbook evaluation formula `StructuredObjectiveModel.objective_apply`.
The later `PrimalDualObjectiveModel` in Definition 6.28 adds nonemptiness hypotheses
on the two feasible sets in the same real normed-space setting.
-/

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap06/Definition_6_5.lean
Definition 6.5: a structured objective model consists of bounded closed convex sets
`Q₁ ⊆ E₁` and `Q₂ ⊆ E₂`, continuous convex functions `\hat f` and `\hat φ` on the respective
sets, and a continuous linear operator `A : E₁ → E₂*`. The shared model exposes the associated
primal objective as `problem.objective`. -/
#check (_root_.StructuredObjectiveModel :
  ∀ (E₁ : Type u) (E₂ : Type v)
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂], Type (max u v))

/- The primal objective attached to a structured model takes values in `EReal` on `Q₁`. -/
#check (_root_.StructuredObjectiveModel.objective :
  (problem : StructuredObjectiveModel E₁ E₂) → problem.primalSet → EReal)

/- The textbook evaluation formula gives the supremum of the saddle payoff over `Q₂`. -/
#check (_root_.StructuredObjectiveModel.objective_apply :
  ∀ (problem : StructuredObjectiveModel E₁ E₂) (x : problem.primalSet),
    problem.objective x =
      sSup (Set.range fun u : problem.dualSet ↦ (problem.saddleFunction x u : EReal)))
