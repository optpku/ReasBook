/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Analysis.Normed.StrongDual

-- Declarations for this item will be appended below by the statement pipeline.

universe u

/- Domain review for this item: it lies in the real continuous-dual / operator-norm domain.

Sampled owner-style declarations:
- mathlib `StrongDual`
- mathlib `ContinuousLinearMap.sSup_unitClosedBall_eq_norm`
- mathlib `IsCompact.exists_sSup_image_eq`
- project `ContinuousLinearMap.norm_eq_sSup_eval_closedUnitBall`

Best owner abstraction:
- source-facing: the textbook dual norm of a real continuous linear functional;
- core/canonical: the existing norm `‖·‖ : StrongDual ℝ E → ℝ`;
- bridge/view: the support-function formula `ContinuousLinearMap.norm_eq_sSup_eval_closedUnitBall`.

Primitive data:
- a real normed space `E`;
- a continuous linear functional `g : StrongDual ℝ E`.

Derived API:
- the canonical norm owner `‖g‖`;
- the closed-unit-ball support formula from the strong dual API;
- in finite dimensions, existence of a maximizer on the primal closed unit ball.

Source/core/bridge triage:
- source-facing: the dual norm and its finite-dimensional attainment formula;
- core/canonical: the norm on `StrongDual ℝ E`;
- bridge/view: `ContinuousLinearMap.norm_eq_sSup_eval_closedUnitBall`.

The previous local theorem `dual_norm_eq_sSup_pairing_closedUnitBall` duplicated the
closed-unit-ball support formula. This file uses the shared norm and support formula to state
finite-dimensional attainment. -/

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap07/Definition_7_6.lean
Definition 7.6: the dual norm is the canonical norm on the continuous dual `StrongDual ℝ E`.
-/
#check (_root_.Norm.norm : StrongDual ℝ E → ℝ)

/- The textbook closed-unit-ball formula is the strong dual support formula. -/
#check (_root_.ContinuousLinearMap.norm_eq_sSup_eval_closedUnitBall :
  ∀ g : StrongDual ℝ E, ‖g‖ = sSup (g '' Metric.closedBall (0 : E) 1))

section

variable [FiniteDimensional ℝ E]

#check (_root_.ContinuousLinearMap.exists_norm_eq_apply_on_closedUnitBall :
  ∀ g : StrongDual ℝ E, ∃ x ∈ Metric.closedBall (0 : E) 1, ‖g‖ = g x)

end

end
