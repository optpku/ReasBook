/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap06.Definition_6_6

noncomputable section

universe u v

variable {E₁ : Type u} {E₂ : Type v}
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]

/- The structured saddle function from `Definition_6_6` gives the primal objective on `Q₁`
by taking the supremum over `Q₂`, and the adjoint objective on `Q₂` by taking the infimum over
`Q₁`. At a feasible pair `(x, u)`, the saddle payoff lies between the adjoint objective at `u`
and the primal objective at `x`, by `iInf_le` and `le_iSup`.
-/
#check (_root_.StructuredObjectiveModel.adjointObjective_le_objective :
  ∀ (problem : StructuredObjectiveModel E₁ E₂) (u : problem.dualSet) (x : problem.primalSet),
    problem.adjointObjective u ≤ problem.objective x)

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap06/Proposition_6_4.lean
Proposition 6.4 gives weak duality `f_* ≤ f^*`. The adjoint optimal value is the maximin and the
primal optimal value is the minimax of the structured saddle payoff. In `EReal`,
`iSup_iInf_le_iInf_iSup` gives the inequality without attainment hypotheses.
-/
#check (_root_.StructuredObjectiveModel.weakDuality :
  ∀ (problem : StructuredObjectiveModel E₁ E₂),
    problem.adjointOptimalValue ≤ problem.primalOptimalValue)

end
