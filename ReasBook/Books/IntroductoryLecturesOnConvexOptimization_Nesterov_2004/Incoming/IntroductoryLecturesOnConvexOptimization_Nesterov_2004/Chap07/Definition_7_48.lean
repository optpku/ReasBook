/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap06.Definition_6_6
import ReasLib.Optimization.Problems.BilinearSaddle

noncomputable section

universe u v

variable {E : Type u} {F : Type v}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap07/Definition_7_48.lean
Definition 7.48 (Bilinear saddle-point problem) uses closed convex feasible sets
`Q_p ⊆ E` and `Q_d ⊆ F`, a linear operator `A : E →ₗ[ℝ] F`, and linear terms given by
vectors `c ∈ E` and `b ∈ F`. The saddle payoff on `Q_p × Q_d` is
`(x, w) ↦ ⟪A x, w⟫ + ⟪c, x⟫ + ⟪b, w⟫`.
The strong-dual-valued coupling sends `x` to `⟪A x, ·⟫`. If both feasible sets are
bounded and the primal space is finite-dimensional, this coupling gives a structured
objective model with the same payoff, smooth part `⟪c, ·⟫` and dual penalty `−⟪b, ·⟫`.
-/
#check (_root_.BilinearSaddlePointProblem :
  ∀ (E : Type u) (F : Type v)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F], Type (max u v))

#check (_root_.BilinearSaddlePointProblem.couplingMap :
  BilinearSaddlePointProblem E F → (E →ₗ[ℝ] StrongDual ℝ F))

#check (_root_.BilinearSaddlePointProblem.couplingMap_apply :
  ∀ (problem : BilinearSaddlePointProblem E F) (x : E) (w : F),
    problem.couplingMap x w = inner ℝ (problem.linearMap x) w)

#check (_root_.BilinearSaddlePointProblem.saddleFunction :
  (problem : BilinearSaddlePointProblem E F) → problem.primalSet → problem.dualSet → ℝ)

#check (_root_.BilinearSaddlePointProblem.saddleFunction_apply :
  ∀ (problem : BilinearSaddlePointProblem E F) (x : problem.primalSet) (w : problem.dualSet),
    problem.saddleFunction x w =
      inner ℝ (problem.linearMap (x : E)) (w : F) +
        inner ℝ problem.primalLinearTerm (x : E) +
        inner ℝ problem.dualLinearTerm (w : F))

section

variable [FiniteDimensional ℝ E]

#check (_root_.BilinearSaddlePointProblem.toStructuredObjectiveModel :
  (problem : BilinearSaddlePointProblem E F) →
    Bornology.IsBounded problem.primalSet → Bornology.IsBounded problem.dualSet →
      StructuredObjectiveModel E F)

#check (_root_.BilinearSaddlePointProblem.toStructuredObjectiveModel_saddleFunction_apply :
  ∀ (problem : BilinearSaddlePointProblem E F)
    (hprimal_bounded : Bornology.IsBounded problem.primalSet)
    (hdual_bounded : Bornology.IsBounded problem.dualSet)
    (x : problem.primalSet) (w : problem.dualSet),
    (problem.toStructuredObjectiveModel hprimal_bounded hdual_bounded).saddleFunction x w =
      problem.saddleFunction x w)

end

namespace BilinearSaddlePointProblem

/-- A bilinear saddle-point problem can be evaluated as its canonical saddle function on
`Q_p × Q_d`. -/
@[implicit_reducible]
def saddleCoeFun : CoeFun (BilinearSaddlePointProblem E F)
    (fun problem ↦ problem.primalSet → problem.dualSet → ℝ) where
  coe problem := problem.saddleFunction

/-- Evaluating a bilinear saddle-point problem as a function means evaluating its canonical saddle
function. -/
@[simp] theorem coe_apply
    (problem : BilinearSaddlePointProblem E F) (x : problem.primalSet) (w : problem.dualSet) :
    (saddleCoeFun (E := E) (F := F)).coe problem x w = problem.saddleFunction x w :=
  rfl

end BilinearSaddlePointProblem
