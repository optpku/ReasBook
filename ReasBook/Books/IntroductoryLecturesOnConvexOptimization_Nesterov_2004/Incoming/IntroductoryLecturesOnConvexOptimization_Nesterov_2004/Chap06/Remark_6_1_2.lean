/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat

/- In a partial order, antisymmetry turns opposite inequalities into equality. -/
#check (_root_.le_antisymm :
  ∀ {α : Type*} [PartialOrder α] {a b : α}, a ≤ b → b ≤ a → a = b)

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap06/Remark_6_1_2.lean
Remark 6.1.2. The reverse inequality `f^* ≤ f_*` from (6.1.28) and the weak-duality
inequality `f_* ≤ f^*` imply equality of the real primal and adjoint optimal
values by antisymmetry. In the structured objective model,
`StructuredObjectiveModel.weakDuality` supplies the weak-duality inequality.
The corresponding argument for Lagrangian problems appears in
`LagrangianProblem.noDualityGap_of_primalOptimalValue_le_dualOptimalValue`.
-/
#check (_root_.le_antisymm :
  ∀ {primalOptimalValue adjointOptimalValue : ℝ}
    (hgap : primalOptimalValue ≤ adjointOptimalValue)
    (hweak : adjointOptimalValue ≤ primalOptimalValue),
    primalOptimalValue = adjointOptimalValue)
